-- Prove2me | solution 1 for Hlawka310.signed_cases_Tail323G2S2
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-12-01T21:20:40.153284+00:00
-- url     : https://prove2.me/submissions/8f9cb635-649f-429d-b785-a10972f46c7d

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

private def gridExponents310SharedP127D40N64 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10228906074487, 10228906074490), (10459437079559, 10459437079562), (10691579667199, 10691579667202),
  (10925320797337, 10925320797340), (11160647726304, 11160647726307), (11397547995876, 11397547995879), (11636009422886, 11636009422889),
  (11876020089349, 11876020089352), (12117568333071, 12117568333074), (12360642738722, 12360642738725), (12605232129332, 12605232129335),
  (12851325558194, 12851325558197), (13098912301143, 13098912301146), (13347981849190, 13347981849193), (13598523901494, 13598523901497),
  (13850528358648, 13850528358651), (14103985316265, 14103985316268), (14358885058842, 14358885058845), (14615218053893, 14615218053896),
  (14872974946330, 14872974946333), (15132146553087, 15132146553090), (15392723857959, 15392723857962), (15654698006664, 15654698006667),
  (15918060302100, 15918060302103), (16182802199795, 16182802199798), (16448915303543, 16448915303546), (16716391361203, 16716391361206),
  (16985222260669, 16985222260672), (17255400025995, 17255400025998), (17526916813664, 17526916813667), (17799764909001, 17799764909004),
  (18073936722719, 18073936722722), (18349424787595, 18349424787598), (18626221755262, 18626221755265), (18904320393124, 18904320393127),
  (19183713581374, 19183713581377), (19464394310129, 19464394310132), (19746355676652, 19746355676655), (20029590882679, 20029590882682),
  (20314093231841, 20314093231844), (20599856127164, 20599856127167), (20886873068661, 20886873068664), (21175137651004, 21175137651007),
  (21464643561267, 21464643561270), (21755384576756, 21755384576759), (22047354562893, 22047354562896), (22340547471183, 22340547471186),
  (22634957337235, 22634957337238), (22930578278854, 22930578278857), (23227404494189, 23227404494192), (23525430259938, 23525430259941),
  (23824649929607, 23824649929610), (24125057931830, 24125057931833), (24426648768730, 24426648768733), (24729417014337, 24729417014340),
  (25033357313047, 25033357313050), (25338464378132, 25338464378135), (25644732990288, 25644732990291), (25952157996234, 25952157996237),
  (26260734307341, 26260734307344), (26570456898305, 26570456898308), (26881320805860, 26881320805863), (27193321127526, 27193321127529),
  (27506453020387, 27506453020390)
]

private def supportGrid310SharedP127D40N64 : PowerGrid 64 := ⟨fun i => gridExponents310SharedP127D40N64[i.val]!⟩

private theorem supportGridValid310SharedP127D40N64 : supportGrid310SharedP127D40N64.Valid (127/87:ℚ) (127/87:ℚ) := by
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

private def supportWords : Array ℕ := #[451421114619610239733928714002805238537747914792548986621420052841938813111693561856272153609991649296401764556551670705890003722907207785103950797608714494294380235353134588388631982171914751400575127757546718306264956594954320029301894617260930001568726477774277968989961515150780542774902750240307151767632466041021202939154938403257019470900943250062711388557785052826052003853991905582330532327555676740731908,
  977563336571210530043461249423591810255328650912584761828724742848734397200415159604958792347017379160396060501904014031182335001697250286936288848506668941874689095286112785298267640104429651141352829140877711213104371600239070223777640635342973082220393653812993067196020334286204710047891925872964697730895392975932041809390216015018050586819019982633790278035053132048034585068135718190130405302341167329336041,
  998526738504217914529964627549206998708463018661190709977607404208402517781162186003413751731819734603706433603499197414260155925983620308179340468649574094307561146688091528113716015639022593312270012550462578306051442489897665072941928662223175837794412745859256505904493231644816351005303626535226553289744151847516570370723420310831571797946770835725121704850899883526549012375153583193125683059439643892033856,
  963808476181839282512688198500966498716421584410593133781455578822794229935269023298125608054065509626764722755449378232390582785117952203886944512227407971826532113211363055973976188077528345159737561390733676631033068381225869357155976887531737313257406158944751195510771947579259389434821722041931088507326287491391460401376364444207155769223063759808457730721603845272403291280702129419167357024161304124888940,
  875459627597011112530244045540610095129953346038837951014254582800411297244062898789424680282068249179531381223923693695760372208819447774237838405125170150227889463726620170928756844280574836507975114627458756165473246242618601749943716984567782812559167561560850565858876568302016672757128299633808646054534002760157507273095308320719072297179301887139796927051925806243590592162966032858032351204064614205818599,
  776442282837632567398035987790541220402388512056450844727800489434604266234102241055486865216999334229274080344336814948785870002260441687170289861324287452483320677902518341898487264178503592656164077361597997953452337581617312587954348597588430650204827612346415431178068865109710629735014063984930709910735498036942114605545223243304137920507949075204060569547241467225859904935070122567216110645272010237715999,
  1036252728776140643025270050075554809962719120592683304483283776144188318227905249820683154085065733575688759814552308491858895658058873712091586265042824158477886041918642876604954821956492090747316500836495545046639317333674854290777256541375007047670781672878385359577493130614876728800647300235529109319476430817171907250905054072873502445927353463506670222115739398979958927388960663832460583430296557065033205,
  982946086460522391870804414071025538158417048296509040481774076081470853283210971720472064646747394569260413480834770146869930604572541798744865103790574710208990752580829511916562817795548271693639586822946119528826968560590896302622603481038112405365152613395278419240919750507040872676952111095440423236098253838876600153802917713860710740082130962746427917405366335402887440421451649691894882078322416911654525,
  1027851249606476568843661163663158538358264969068905121981857450764899745144304669394382328384703259326890405077209972985537157480255131848919757004709079202912517011534527207852649698128835682350856649819950958360087182525604612412640948790920061611402955242982154140606596743170320140610194538347008758721361369184821151802778904060926258865278625746175725107638200206218865867828363921576739334350357388141026910,
  1096293061406088833213172778838859994061488669511954662270013781307798618453042548552671917712922279658209616514536494432687163499992515590871171676008991662495769352318886632247226907874657100486649992466177634122110031808380861511162150199167060293984597279737226681609987689156334462950343069474986930847725782025855549825838293230318283779228186668423559499934184347369677552573911394261873540035605723165120487,
  1016440071681200922756169872819860261108674728760215026250365706520485832670193182247640720593532393529359873197077347801684051502683535255975878781024421480471695445868517540111950197156606733638231800256846786348846210764632495330208558126432059215320107311170606816887052438963926583050210540108906525914958669461793490835299639733272636955976475186457529237674189248716924633180275143300562424874177399561648444,
  952637820503652270843451794852376663192596991062560950100936966924185516144121566552331110323473839403273452830158407607339615929985060269229218190537990490244826731819800785712520875078821254979175945149809729629212379524424474289738293978712384071516670111782812949682604856157509810100864648475454630594103285384160879905597417618404725249396704916676185601421175802765428206884438041976303806241545068076600491,
  606948881758026910261595108523388227520669856162561386507997217994483139908128715598525880936168482636692155365766901896045358050860324123694429277757378061249229591427074196370768027802968719628986224236333751786863686552940237617834891808313638080975438433205602500409839438466884793190186322543750501153249049695493963129441006268359751919358134677485747647650506069375157279989660238693633431933978515102588525,
  672067354358659685226951403803060995972535024116902027661079322746925019971252932464635674451919709153582245447497080814650813503661120633591603835269359900148545198348040872166073816134578515080889103384854862682660398486677829175716858705947538906242729023643927688869889955694106822101467108812968918732542503016571373222479333407832922843986515063149936883513741494032790432482023118815104734049653596224988561,
  712829534941498098625297574272300590539392686525409202530891952608121573748597108172937783651899967608666798814025922639584698000524611485529822800141069770367512115161236032050133257304066247636882700621090912582555311856158765450112033682651616087548109557777908311297235878825992970113686641932206235300690315859474967628640448901676687098154102570529461541926513856111299904159474035479747115402325251985878375,
  1175734675696069936864784066499808776747798129816245809462189440815284137297220803504245900928652228411754073639499531904129984968334560171828995660920819271671620068635095224976701858453698017849995160190168892680908453756329780925073038796021926085806617407874086833166473276355464150912637899862608327409923483836628603288016662138040699364466420316450612371838640048453234676946183272029258560889227147446784045,
  728883550659541635038096723058352824851834277391556663448123919927747330945453765733131539403295891512584126038554621305383801558458727676317391708796833718688516872567823899083016925894620750870704218384022615231758883978958552290744485917365427047922136470464345109436896115667818266369756558337777480858418032706196471094763025342207907450338774123604425111178558239843879995722662825439349210493953463251662648,
  1055562906794719336559020275653994692375643105086572824570630278673868530152409874030514561782473952046636770091477148340664220404113451172365017329750805725261397556102982255201263197688198627719199904496345854711393535991279657658298158422421484488647547085879625176039051520764149372625269405555047603212811026741599890094255298967487026524775771089900087131101432780432919131403776043120299041145428056086808599,
  645637475314037597889247666657496582895634849428006124243545279586979978547088615676187248030714436052690035765999777101323238163141014820965182945198433234890790750597788398824672156293206914825839810241941671645240582403458665859009873243672725209742491331236693319936355382592528424899991077693852072046506407514860068066996944994289863784594791737715807721969902845663990236000506201146589305369454481629933261,
  1193143366155178072503261484405756076198066447113998939578155129467323297048730517761129937054058321407916019454976346605291629276677214093652700963619632524151552384813387592329576703240704816907044576351983146706159973636488616926093010296786584102731342979969614016494520779626409473405429841537501205028653871591370845098136493179968955291957211622792867751012335730107598359096271739070220800267922402847903403,
  942666276520939846652152847250313213062426473904960682263251212138207264909273719717695001737857748536847876683458626593738566233053216069969278240621491759302585613843727127837290260673709161650845254185176726338173425855307268245104602841421250626465939249316060891535961198154291688734393965158212476419937280412454836670085843787074394446565682674821056825927340372292850311612178400157523190449384260324679321,
  640849871812369064585513501741994472593208494269748130507911664142709493487091916999713911364988649360935973712724891491645183607261109990616078108679835628193196923632161496912995385506742097850541969253617427186272800508635246285251893814719162859892119106863575682739833200758422395483722860693239174987344991009745125509195997368721918745605578848342636920459795396675131104769726743131594792514154595931143535,
  1061878932002438210115829968596648251235504628334120883011331532581841801412747756276196618952983382836635241369737502387363724621874661363463526266009183267272746911176127370685848771459396884822500191725068168744038924635989140504432270104715646885571939641126853693807594975669742467214328951920006793168648582368382386141352028086554008063189924625050111035477484102974751548385789298249564283318957823761118912,
  1055653060639373019483467354497512764748428602657289504860596651885051843135345772322367286684731477087835889526969026782126542681657003997625365958722805306097641418627748568455084106243465895699844071522685816113611609102670332586342456515607617774337299663836791780014498466118387899225112592331781002558774480429959582329503950582899187444008277883516404703701635026255427564427728393906010385877897851055709373,
  1127726785801952453080218476098084006201599963591343761281507684685011784616979522354405975540966358014048850791227045207167419773633987180232924952601167324612665527810019446134498755589884006221960606786880940943311200546694792589196391383503764870921778526728819752413144486572163935446230511414192405544758686234441879543624341929374328900649588931387166266874191639700528726626802791032733806900484829553693877,
  655881904879663923946174893290555519002269133590663879680338202506835108455592757776288149674688605634548143705173681013938731122363657798513168295456291059961355435761595997537834845823079704654820070327105007401623332730870884878502265894618151741064088767171251182370792276709543098410578992003073935322975215052689976911429895256606544237906208628387084715395893812207483317175639099769617298549482857406420393,
  1040014638267560898906011702430314354977369718204503875295667965839855743810536626002447939546914537743079082905975727598954719025402321616990044532257284721412539775116749870146531491678266429001804913192426600277924682865588129649844865917413681207311021607863371181432294276270314623908410357432975474526252152249027382370702643740950434184654234585564904777441242077082021266467346020354544517774960924036260078,
  793309211011650192343831132432950241989051758909471125316870424069555332382821156037032180745684821060207356647046153257150457703742860643578011442977878058197498257008973164657939254096600474536644398314509207873940149064924601410648277819359046042807178144989580103393598877994624961447562214247002122746024701315002872698054535406896106900958147692034728004909910512861246196362643495896145699793543796471554753,
  1166564420561574618570474270193293871966428365154998957285980581205198209734107616145803707625208751094201501917738275833461398748812080543695484471354771572747380292192597307544757424816984772663334932210092147416463245445714179188981953482203517324863825710610054166273677522834577046387879710032121573340364329316934509175897542087216329221301368113346851610193187299137627927682271223023035619474139121755787290,
  695145548959560154638122176429013166498119661980730678746081189056532666375626820892476154387544187919650071502351703898556680252236388545666782731276098303787518326736985405002815091064465322748587808434889349535165259646793422076222607081935252369686486633968072039554063402038587115918110688884220627080081014254681960677143064417027279858909810833325498612969000264805316631684082498655099272463565616868566942,
  15217776580532178049696667308997562872438269957932501672964641565552891833149414815957089802664765528225]

private def model : ClippedChartReplay 64 484 39 4 where
  core := ⟨⟨(74512619/65100000:ℚ),(256391473/108500000:ℚ),(877/1250:ℚ),(246134953621/1000000000000:ℚ),(42795567639/250000000000:ℚ)⟩,![![0,1,2],![1,0,2],![2,0,1]],![![true,true,true],![true,true,true],![true,false,true]],
    (fun j => decodeChartSupport supportGrid310SharedP127D40N64 (by decide) (127/87:ℚ) supportWords[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(4011702347/250000000000:ℚ),(19887659933/1250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(4011702347/250000000000:ℚ),(19887659933/1250000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(973553671007/1000000000000:ℚ),(304580313401/2500000000000:ℚ),(19887659933/1250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(344697336871/5000000000000:ℚ),(37314200201/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(4746728884449/5000000000000:ℚ),(37764899217/312500000000:ℚ),(284315380703/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(344697336871/5000000000000:ℚ),(40203697613/625000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(4746728884449/5000000000000:ℚ),(37764899217/312500000000:ℚ),(284315380703/2500000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(4746728884449/5000000000000:ℚ),(546659254573/2500000000000:ℚ),(19887659933/1250000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(973553671007/1000000000000:ℚ),(304580313401/2500000000000:ℚ),(40203697613/625000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(666645432361/625000000000:ℚ),(0:ℚ),(0:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(344697336871/5000000000000:ℚ),(40203697613/625000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(4114022568767/5000000000000:ℚ),(1058326099669/2500000000000:ℚ),(40203697613/625000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(4114022568767/5000000000000:ℚ),(1058326099669/2500000000000:ℚ),(37314200201/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(3996654377497/5000000000000:ℚ),(65762106293/156250000000:ℚ),(284315380703/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(527121500857/625000000000:ℚ),(2013702761249/5000000000000:ℚ),(43736028563/1000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3579740796891/5000000000000:ℚ),(2013702761249/5000000000000:ℚ),(298628512549/1000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(2461349536209/10000000000000:ℚ),(42795567639/250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3579740796891/5000000000000:ℚ),(2013702761249/5000000000000:ℚ),(298628512549/1000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3930830838097/5000000000000:ℚ),(149491738931/500000000000:ℚ),(81859240767/312500000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(382619428119/625000000000:ℚ),(633122033297/1250000000000:ℚ),(298628512549/1000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8895152651119/10000000000000:ℚ),(149491738931/500000000000:ℚ),(276256877347/5000000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(3698186634917/5000000000000:ℚ),(633122033297/1250000000000:ℚ),(43736028563/1000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(4387695962519/5000000000000:ℚ),(393689468341/1250000000000:ℚ),(31861738671/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(3583033165853/5000000000000:ℚ),(661910400563/1250000000000:ℚ),(276256877347/5000000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(3583033165853/5000000000000:ℚ),(661910400563/1250000000000:ℚ),(31861738671/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(3596657838717/5000000000000:ℚ),(658504232347/1250000000000:ℚ),(25049402239/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(273719829389/312500000000:ℚ),(198207849553/625000000000:ℚ),(37314200201/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(4126287366729/5000000000000:ℚ),(65762106293/156250000000:ℚ),(25049402239/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(4341309625557/5000000000000:ℚ),(149491738931/500000000000:ℚ),(61098784669/625000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(4261469141503/5000000000000:ℚ),(393689468341/1250000000000:ℚ),(284315380703/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(7227791931497/10000000000000:ℚ),(633122033297/1250000000000:ℚ),(6050960643/78125000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(6973969940997/10000000000000:ℚ),(658504232347/1250000000000:ℚ),(61098784669/625000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(66122901403/80000000000:ℚ),(2013702761249/5000000000000:ℚ),(6050960643/78125000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(3930830838097/5000000000000:ℚ),(149491738931/500000000000:ℚ),(81859240767/312500000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(6305305560377/10000000000000:ℚ),(633122033297/1250000000000:ℚ),(81859240767/312500000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(7048878598757/10000000000000:ℚ),(71394701679/156250000000:ℚ),(265472543203/1250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(3/4:ℚ),(1:ℚ)⟩,⟨(2877560714479/5000000000000:ℚ),(71394701679/156250000000:ℚ),(962197476339/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(1518146796743/2000000000000:ℚ),(2013702761249/5000000000000:ℚ),(265472543203/1250000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(2877560714479/5000000000000:ℚ),(1449638777067/2500000000000:ℚ),(81859240767/312500000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩],![⟨(126914436931/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(126914436931/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(126914436931/10000000000000:ℚ)⟩],![⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩],![⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩],![⟨(126914436931/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩],![⟨(126914436931/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩],![⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(140820384783/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(140820384783/1250000000000:ℚ)⟩],![⟨(140820384783/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩],![⟨(140820384783/1250000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(140820384783/1250000000000:ℚ)⟩],![⟨(140820384783/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(140820384783/1250000000000:ℚ)⟩],![⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(1010143301691/2500000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1010143301691/2500000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(1010143301691/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(140820384783/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(140820384783/1250000000000:ℚ)⟩],![⟨(1010143301691/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(140820384783/1250000000000:ℚ)⟩],![⟨(140820384783/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(126914436931/10000000000000:ℚ)⟩],![⟨(1010143301691/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(140820384783/1250000000000:ℚ)⟩],![⟨(1010143301691/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩],![⟨(1010143301691/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩],![⟨(140820384783/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(126914436931/10000000000000:ℚ)⟩],![⟨(140820384783/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩],![⟨(140820384783/1250000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(140820384783/1250000000000:ℚ)⟩],![⟨(140820384783/1250000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(140820384783/1250000000000:ℚ)⟩],![⟨(1010143301691/2500000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(140820384783/1250000000000:ℚ)⟩],![⟨(1010143301691/2500000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(140820384783/1250000000000:ℚ)⟩],![⟨(140820384783/1250000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(140820384783/1250000000000:ℚ)⟩],![⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(1010143301691/2500000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(1010143301691/2500000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(1010143301691/2500000000000:ℚ)⟩],![⟨(1010143301691/2500000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(1010143301691/2500000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(1010143301691/2500000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(1010143301691/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1010143301691/2500000000000:ℚ)⟩],![⟨(1010143301691/2500000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(1010143301691/2500000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(1010143301691/2500000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(1010143301691/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1010143301691/2500000000000:ℚ)⟩],![⟨(1010143301691/2500000000000:ℚ),(1010143301691/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1010143301691/2500000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(1010143301691/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(1010143301691/2500000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(1010143301691/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1010143301691/2500000000000:ℚ)⟩],![⟨(1010143301691/2500000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(1010143301691/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩]]
  bank := ![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(-1:ℚ),(0:ℚ),(1/4:ℚ),(-1:ℚ),(0:ℚ),(1/4:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)]

private def tree : ClippedChartTree 484 39 4 :=
  .split 0 false
  (.split 1 true
  (.split 2 true
  (.split 1 false
  (.split 2 false
  (.split 0 true
  (.split 0 false
  (.split 1 true
  (.split 2 true
  (.split 1 false
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3355843792314277259850781596598101764742539759561574423853291520454775175498133017832552280775017663927252473522279997268061428350622460746716480541143926012576930762170046559136629600059500945007569268398247506651270468199640329995794905064358144 (-104842215748409491792617/27125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3355843792314277259850781596598101764742539759561574423853291520454775175498133017832552280775017663927252473522279997268061428350622460746716480541143926012464964562373078400107911090622277809237417818649371461354635156201990348205333938830655744 (-104842216646992396378809/27125000000000000000000:ℚ) true)))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3344572295323435226212677845100308739055568296098617839088144037154306001551879738202850162468953814855472774693611993877856626309481893173262767073803633499644534618125457285928787079158206968353691574642487289727917844426708907164634718002299136 (-104490073868644279562049/27125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3344572295323435226212677845100308739055568296098617839088144037154306001551879738202850162468953814855472774693611993877856626309481893173262225261382132047579932502862959458955896426186721570173131922363415385872552009063454324864567758584889600 (-104490073726532140968183/27125000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3315913794417270411927979450321687417554555419105636064966746770376046012726034081957214637325353721818346742460264206711130078583839360859211460522478497547289254761714515355684769530526934330750189178836541090672712672337740932103846486457270528 (-51797368732465645597071/13562500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3320189189827589359587307187579421535539308190275549993210905888130876096795996706064464425313969714646007443211151828535319047884425226901886480334442444596128502810838572601432817553398445697333795156633803855858717949301932491961885504053788928 (-12966038176458901966287/3390625000000000000000:ℚ) true)))
  (.split 1 true
  (.split 2 true
  (.split 0 true
  (.split 1 false
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3338746560510539802474465402764280663946853221017166772576861790358649337045606016660048394187675936042472007849052431492379863047252724924253878489648033487407488749300211996575322719499031717135015553780988849642789555490477411681843357979312256 (-20861613462846551937807/5425000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3338746560510539802474465402764280663946853221017166772576861790358649337045606016660048394187675936042472007849052431492379863047252724924253878489648033488140299433974810544135334937011516548935929627255411111466312615224549565922455959377870976 (-10430806736905448792139/2712500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3355308371592861833365378379758791453339395258515148521040746824550853774477104569056341474520926432876869835091526508729359668029361910062460951262843354643639577997069143513152563705195557180423975437027315397281006703770907072639122639562272896 (-104825487805765827211827/27125000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3352910673418682338198325132945248300017081945596382589701525879183559446189562784996444985820004461326409071174710803030861699635799137222379624430427818734776575350540315925239024773849333428917468162419908385240048259503975402170426959377358976 (-104750579746625539116063/27125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3348172033333797441520449425614063094579927103048624993716834965572509568184361608125796349149433968183205422432851944478988886780135578298627793521137153685180343286503475741260223064157565450339941066853863725218286301642983862117517055345639686 (-52301268028601240019477/13562500000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3307023533939976728795950272089786348924641947349342363987109627876682056447560614768321054236434442805464930545363089878602123620486593455952639681527532215241255481863795345298604514850274152428219148370234837512439862594392985189831325083238663 (-41326795366489100635297/10850000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3308389044317491177260077575756210880937965238954155242135834561158669515909365877480125840362534852772777542941963733911275375711914290700631207493807957259344870684641329225294921226485712784741788044454498366767775012671180644932111712204964103 (-103359647680894475271081/27125000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3288842098617611259224233176013195906433641139647182266603401247950503355681577943606133606223837726251269856111723405932152907330250140291365397376035322371586316043697465061915281007320097057008577161105322627338157730648658491097081231911600258 (-51374484107741588400447/13562500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3355519299643164086130991452847147336278854113449626725564055272359955201814036000093619714049298113863591739866976667512846971688966832407351123970091846732135711782779449119051063040376059859202317291094229846357666290555567191819860997833048330 (-104832075584505268644843/27125000000000000000000:ℚ) true)))
  (.split 2 false
  (.split 0 true
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 3357574376481991858282737232925422373879363166870837313162438077681872736282324267457377610196146726059730881205094633502192828474100168559330698289573336627850344508349142793482369059309544056832178458664300056904642276359733755631928763050443013 (-26224070525057030811/6781250000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3324600341844253578340552322072908430168203762991209968875256234504239325036801088636712408323726933799807719909562424694653244869805321319616053030494799031343514625604123195903617151546861225211562898273792257684677441438025674129304059241644293 (-103866117577806899503197/27125000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3300440302268733316184154210847993342683009537068209685663712346219447017338265245711047336237649459051200730321791537178701379797670272563213185746394531732978170407754812484243812169432247488080836988862205111381703774876153437253615926469156994 (-20622263572386112772841/5425000000000000000000:ℚ) true)))
  (.split 0 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3296646931370503341247642978885783696017988950608364538468177911783649231613740759874229514406679137410290906604110247068526150439922937073987990579907612133755908275564397863566946380626897141333878416317016064027197021267231397223048811085246593 (-102992804940410397438603/27125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3357162079605202114205696521280732732707054289142717354689988342558345152370648885092659609925282719480500782798318880771510058719271020378640286394403776836196258374531307532433709283141328969499585035740889106747355178477770814056754334541365512 (-13110424966754692688253/3390625000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2692581580015061890208588191289337825600406224777387208072551035078428433533129180486252974395063243121255814568319241392505135203743058060558453307302119789628037570185928650698303730113838792250478328281590386702033980882651551436043959881519234 (-20917014599291546350239/5425000000000000000000:ℚ) true)))))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3255582693799691259971044775036291414375431842779904530278655373613900945691889635977273513796463096362767808974273339467214246827585846013901530376190391545854444860096028790841224171238508500651408580553482476970298419308440386432590257980784906 (-3178434047157152270211/847656250000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3354341874157133125849491288488279544338908205171974036185040140055910370926669017344485740521021008213590305010195113976229508539140361812366654044613876887372877933735763621444432050428148682422170442426970491872597767124404576205701393395216650 (-209590586427452440290861/54250000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3343126273881029277055652788677979805837784376749757365813611673466003307436720757472972890553896911207438492013469359817868404456310373297122996604192613534858596383481687746575050905053402351494338278852415243034099113940793625552174578596659466 (-13055612239959916353939/3390625000000000000000:ℚ) true)))
  (.split 1 false
  (.split 2 true
  (.split 0 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3344415544890399385371030177842084659059844104066293636010065736038553185812565550385398564142456661711937293204880208773906754051292908389744533127471998866704353495504177640090623265222407232747803048112537339865051554353194985345203347415974155 (-26121294298501231052787/6781250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3318965739413812923782032954101090590392063205257629283386368611387542089886450290640174697338422871016963294825467459042679252223326867830586184995622509613947381445218338673984477049687782062106823427474426198534066112429123196812863802043613454 (-20738016402407731893003/5425000000000000000000:ℚ) true)))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3310588238827635111398795242540232227578121060986166716638396932067777775112227339944452775472652513901276619069697332889511898358644784581680725482394671665564680234861350551387097275043898208474195208941282134906982958507473314437594194496536849 (-20685671194523903903649/5425000000000000000000:ℚ) true))
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3306804531340946660551515878028863717623248279766271366283184702426781143907903246026635801298525183837449746560019460902945247367499307189485851949879082155265323297121842069879624279073720895334159312782378119776207798293083853757205803892891922 (-10331014433587712137521/2712500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2811179093093714394910987489005033445778721869800342891070314158841982913894325157141468424088515981304497868061209359368361761799831436878857942059419026548548592181006199628748307545505352252393146728130749753424442963027440526094191904726777985 (-104480919363012864188589/27125000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2600053554957420387326214964096762899913911390581175733900892778191248381022139768363040768858480141251527880612802009438150026398614717173603428249302665045509038759311818455007003876245492471418003470769150665373306346974621473981036985998287121 (-20742974158524972033899/5425000000000000000000:ℚ) true)))))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3294625689495536621591530894092062433523263844808220166766133092943174364330838300367707368959422184069248200641276169491487559802936987136578990227140915687796116121701424859280825843653339380782852544318318021589896244705369685982120996955873550 (-6433103877901294476937/1695312500000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3278412073791881339101731072111763531799585515478831477989754254356814027389813731178378778180423237844522060293121671191838553319989454102890775822493704975317384425898179055060139386120883132683167276027509047812981913002410354283136568006897937 (-41577383116812454806703/10850000000000000000000:ℚ) true))))
  (.split 1 true
  (.split 0 true
  (.split 2 true
  (.split 2 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3357811273322878438722103186031024534736919550921549213126721852188094961845369221698151268694561000361324748488308883794312930532074891137161466311374374957536954437129091362088501103462191702571483097656827639080978978452210222820098898068324628 (-20489000642057544143/5297851562500000000:ℚ) true))
  (.split 1 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3297894787758981105348146284412172735313005765001496954842397069328822391847832076916866227676994404034708901922300694727005215940506162344486524742793279399331281893246764351558501908962386554941905051613373460689888528146635383195144597277065493 (-10356378993373799781313/2712500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1703627730304998829676441379704766798564330267530744553425694782033700488802565662791717685619585404204067253672545475582548130261318191015146767482267486699627426478267980084628220288671345176475160294021458467797365857565598231170186171767558423 (-4179006209764907350829/1085000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3025223085703235860527303689813337626067664311056502044206419992535347126166492109824713224489507129389481044665692809991355972214135253528009427377783185680283794450134867439208841131072698041302174316273789489124390450064142905616561398884942101 (-52447411387374816009079/13562500000000000000000:ℚ) true))))
  (.split 0 true
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2954943776396565255575896570152402183735763584145381812410938870857397092197344736367399939878337042165414324647860834810708447364044958077631190902895016108080388429951510527992043315382295733153873280159518643186514352536608717383423702527213699 (-209431424758823024318629/54250000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2669663119517558071759947270479016890383829649178176628053219877978322779682520631358929902257824078351057090295172441493636795179947343439736982027050572446467026932621928002425805983191333482562988497901108230703951623726929822150366942168776833 (-5922483430840723961279/1550000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1594855849056371983412553503733085762332983570308231519395051924860337310372677708166216935985248521252696398919802715826086457921518049356224800570531746130823022609453732679200569538200833135104764678426507230060064647014071416125936393066963075 (-12936141495092130025211/3390625000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 2859119876830021668943892936989571587331395309388220893607042283039805670269938192219824702322542523033430630775019455571026098205432379452774941492387116968009128628634163942509380913700443316991211126738645459296594231034481291941933176155152515 (-52073641274929020061503/13562500000000000000000:ℚ) true)))
  (.split 1 true
  (.split 0 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3102648865525277211108219214507287557065716342380199675185620378044891528711186807684062776367045295237011736500833587179459382472378023576577767817669648643276267864515440151716986309018138537311607521606547083126829802890858390836847585257582876 (-207566445971234264533163/54250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2034001069208739155860276234482780590348916788190127978513507043600055962752383582306645596806536224521882065579085158613180590078354213849379637138560024724743162271887973870451126784355729100430975825502482592788001529518672967320458186262069533 (-52218082004037174765747/13562500000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2240545134444085330436154714519049526690671558551863529297930066422149177421705797612904919838077673642974252653494788879698822805049116444742308428669947627716054418577718709341780257452459309255853998457164711860443244183324376814171200924254337 (-416517028571346238395571/108500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1369311979961681675382471946712934553552911449249035723437470362548916095403752556173418256625214323573195412166004521999860471532819736650560119729903853123601046032752340329369385623304954052860748839914044879290453347423146516755942263202480415 (-20766374023007493725843/5425000000000000000000:ℚ) true))))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2941117674516919940300659512785499294449091830844017088785304179963227255592938695127676923976881658063732757498217152922260813934053633848484206097509477795343754653285532056037749006859269999852915773239683363034010718067065910726890978505470083 (-104116959747041012945281/27125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2421143278300880067035524732625465739604217132476301363573111258545111978026910264754240509120340828428623789524462966808353232317184478725470958538862846361345052272313657129374959522581304524545546759012216123343707919214579366746923258966524192 (-29870466951750296320343/7750000000000000000000:ℚ) true))))))
  (.split 2 false
  (.split 0 true
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3302011322934823529976051007101561296114707805649760266887447369152966647578755623668288127300949932681947533442648454500016703074979826608932135594512021891734227527937665099183860683729052987624144523327316112088462956436061096193948970731421974 (-51580198018584929039351/13562500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3087251169947051451419373951950485007680792988160481826429493459158772515835006374810755062187934805379077295102880272381828295884330641333129005824310391305498210888595143184510854293366227090520533367392259338670106521510515988955399592085238041 (-41620382896403777371057/10850000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2738407483158097880769207608158826860577640870256792446100929695651025650110434424595101510762512196771023019091186266414897307917834026779593447022655022696426044847450093618325709747990406527146755319349743748112302351154370201715165909205942403 (-7329453272790171017203/1937500000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3319332245785239121312407446765353725185216441144480622800700834922735846532884230575185028307659131051578796537691616016227258781049840703939888022900696608400024932505889702224494191840087388740693332663511815880404649020513055514808775618015520 (-82961225178619373195193/21700000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3172287211944587912889585972355446272378876167106859594541749258904687100819066552098252131611531415806963158730475970006612045691148898711997793699105765707453189603584107455116409098711111703673645513831525951753219861433129351355696272697315612 (-206932038433204273094281/54250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2825369252933235973467324816818169408281330425604499970860864078100554962553388283089199500850596043050254178516932736444544439281788684553869229215798744086626383287376116895889794995376344650403140847572237877496666083518235258421078519773581599 (-82912491286475965614981/21700000000000000000000:ℚ) true)))))
  (.split 0 true
  (.split 1 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3325173165959128034145322019414878901163258525803542723588932756524201905227539335364329195434769016084471088842776077250852099622192711821495461834414680742833362343948897175246816505090692684970695352477372900107000256767887882660464073317167387 (-207768028520676302097591/54250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2437272111242898409139670243245872458052772037744228986626921493576601334595084501966331795334851859991858791961120217818544036689784578656979559005427374505046875962706204992935071135431138931265198702944724057325899291448268390567097998113227035 (-20961721223524475533051/5425000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2718000389643307964981807088269169097046784964286746780227979051581369846160209988552236871725121810047895040992666670490042861436483641673460397487373151778491089892689933518517899371006597366918360629589199126039565802360652467961806073942175875 (-6436330936982309037723/1695312500000000000000:ℚ) true)))
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2807199148026020070841468940336077199770194738209807906496135848762577546853158586200906287278419487355189823534790099624516105240105843143338909113490948545437338497647225331283972383401229658598810643244656888134957356750218691042369001516130589 (-209246034339107785850961/54250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2391454699399492615724106107370300843656534705673251646187617469831751900794479071962124935695110163963159909873363264077561975073975901345109715505270093696444795769075751941708133635923187949819621363859603234399332334807407337079770983509246239 (-104902597570718834306421/27125000000000000000000:ℚ) true)))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2812905900456379275822947184515806260445738805004559918737842790669260052884355212706090404660837371474058389417010965830506382648537531792308692382365610800502119247489964780822060321463298104890387733814699265296787404387310220545722055026667804 (-208939082512318475244597/54250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2382206007099499570592612762547671546830762863365804492931433639076407708733844241370198602914260234114736322228350245676488937423217120874599424479536799071416573741312455486939003118425219962206260327845449349173554895858901329255450379539378462 (-418354363668054568386013/108500000000000000000000:ℚ) true)))))))
  (.split 2 true
  (.split 2 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3218719357415456325071632511778064520372454126139965130423115790530022696499449574228123029268486671517637881791439969820714731646710101071636272782793684819755043229563100205166138017015577009802159822402388315908576599416053216670188621235290386 (-20957968836426982871639/5425000000000000000000:ℚ) true))
  (.split 1 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3325200332908555522387020012130399558898561070995174987168100438318668624932062575180627827342556283402765979103221739540559314587987091653335729647105433910485563174214385262607402927749281182738420276439219040406356877098963028148619020218769683 (-2077697245253837515611/542500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1866493383748667558475162116366349468435742332990465114289264185771476512985799231645708349669739098549910116083931025603815523415633162944713847315909219366433953251763981100985603203306595655774763249024817026747638226140517419537324685225492755 (-104115560975975484015379/27125000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3112567328618735044384728767061251597507247452329579915605787227220300237802674234685364972499951539216346408747624614169851955176155869201518003371851570622994558745474158351220646551711409665042824086468665100566616819868001809498126501664964737 (-20412995349369823213/5297851562500000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1455772450495510649909058075205963846055702587923043288549372302858213363916816869469552134776622360968094870244830352594339090489771684093926261958623192319839950390854312137325045950196870223302182548334221739182343847617650683368123989155279123 (-418497614544725134578051/108500000000000000000000:ℚ) true)))))
  (.split 0 true
  (.split 1 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2592293705255019416059289715747062237960963314693028620162857526336444023578989725272713473380603909355532852917508787962038210475670107726108679426262047991725509163245308713686569939245934983145434928452324786086980669477136256547823416692863265 (-209095299987886937721389/54250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2118096686748856852627374548617577376485931252141321426480070884824208860577428253682024959400667492951126786845071037216365585685882197727323411374876440369780131628917554371607974209438946649334063530652689943385234899087602914981793773199917346 (-7490555057447429444931/1937500000000000000000:ℚ) true)))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 1843683200344903491973681536515780208960874129977626821051641486632463225476052590996676257491473579050074378208514467724634890289777961035655143634620461083387390030819798032753416232198725183767240695607903460251497011354094697309568148946735393 (-104820401327997783794897/27125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1061099630744029943043178062327212840605251936976831228014011688009982349765597013653256636330966617823666434352619928682630144000332746191208476487148658790516568250975118227515921646737826108226620614908587801192880132079144266801773135247921442 (-417275626184996901694921/108500000000000000000000:ℚ) true))))
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 924659084075481793809036923337230344934458160626688107204160574284174985958930094442179446407194898184637571285920713449050013046851803592280979916896765476409172759346506052726649413227824829531315576277713084739828700404183491798316010871251074 (-104274662899681845262407/27125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1106236306035860839414576295419467961400219049445445926395877930612681565545721430827164129317047108872039216430399130264706365567078863648444773696085120042426092583325193325798686178541558679675136224344540717667035800251537616454055263821816100 (-10479352692243738943303/2712500000000000000000:ℚ) true)))))
  (.split 2 false
  (.split 1 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3353204482804631008305797069214508469935883163410392571503537802098863434263439817468467305060568661474837444254060733318374610478059246517929032699970611530950227008638411631547123847767588267142984659534609530500662955267176738849243098349367426 (-209519513870047405556277/54250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2821717056403076657976604535930115187706939768845282359622679894363678180336598451916579021334459326455365754351754830433609375498079424624551167815888455168137096736381847826593785525945611406013893213084775681728890422328284314906691803329757314 (-5128207021966017585383/1356250000000000000000:ℚ) true)))
  (.split 0 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3301554381617652189919479337720164917918673843264283495664807130667471942763259948531000465743613955492156051138562302419866319792666945837854866655068697523688947186347101627475461033167799442118173240448112541546921839269133428999393469193863461 (-103299827079034756620857/27125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2890451756632075192900995621743525845632843182816635578407515483044158944083242938818045854046994178757783850264746671815383462055087885949114300669652501992950782275715707809949812790185493007693177023313722428081220707463910226481017923885195557 (-208346232527186071979191/54250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2676084339275626730328837817268160396182247320364017536546738203011132734639265722254098947384603140496138857502598744530836651414424786797678984398179323831943620796785469211674038493834245873181683522406636480611952918387765274633180408557601060 (-208294193188772138702587/54250000000000000000000:ℚ) true))))
  (.split 0 true
  (.split 1 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2767024413161782001053450457339009209453232924753973007362037329284847509906036551079320366177068605823599635887438537812508269476526002271214212311350725443908367108643582526112103515683001914335454122580707754210509515813977984109734512895340837 (-1626625339199707712093/423828125000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1696031611613243023493556628035327975257193489197286924617280465363446757976163171857071563691602188710425386658718744573899180906491660009292781475921053393534599502139965339515318719470314790761110226770979945157210570202080198358647133241536805 (-41812454332193560723343/10850000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2536885083963994040328739987667393420918194139059227219074809770423260108261450715674080733328787965798001503071610379008654012321223773204327821317832829606825565548216597529801381271703015209876127004425568037304608669443758891865748150656540965 (-208783623756210005021011/54250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1835988155407772381959901157153897503401126279053161052885163696276528524473381600370834240074612056063379150882502763772219825761241894081827664303822378655405149940675683698521890233184540114056680653995320328098366494007295817109888270209753381 (-104694733055761972199413/27125000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 1380332124064721861175335146231034536330915957791249277647297091043466077214602555683129154536387261991168478144558334990626055520241477294407015166242109724448230326270613913995437916832881586474617845242379568224370951540305070460830320056369444 (-20913005467191031276877/5425000000000000000000:ℚ) true))))))
  (.split 0 true
  (.split 2 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2937965188365256465017234217261156196962951304470457889294926632740331735327913426243011702298559214604575608031972294206494009790821657607898938911260614390539034655752699488387509424062587531536037288773060038754505297216865497004406819858497806 (-20887461482567272355053/5425000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2479689070147917946725146581475346608994487222753693775440932857901910937420248598884146537798470104348674822621508411751787704520421473918424411221587837817001729270946129987735590533784065594107775907760577141198376763412885349535928796991275278 (-1470818608872014492617/387500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2428538080260012394660700943696293105979555745409936312245613324038017317642168790760784722294455063888541141698176477362062041042441792012762665262343019945449597934152896223272831890392845733765858401662061087309777764151379118885534935345942659 (-205664182401393569707223/54250000000000000000000:ℚ) true)))
  (.split 2 true
  (.split 2 false
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2920798463348601222983680132028929338933224119114805988720488704014817032807096153790477722909079430688479664321932721783020751819309126480505749738110934498606212254256599906042252653524046747746209307251323744811299254070648629975829181358227730 (-14799332736549183785471/3875000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2176498960003999728846744455696949934783438396748888677727781008069547547679754301586570695516501600621570900368826103627657664390032462824906481462893528923898221710480072557066488191200197270437001320978960730674963809989167886794247099185713446 (-419332309726773547536251/108500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2172609007084218274788897412167530512168106065849194756139549640683579035658528160616572023784038303421232728350908168988205397299018340416606498327101666394453086959469316630200174806077608554760681468552369618742966212497354836644747371417518353 (-102962187455734123806173/27125000000000000000000:ℚ) true)))
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2272711636068297211345041851088968251887947918228017423796806712863613896948883879929348885496280749355567560406192465883061681392721556883573171563072673823305695372867671909395707355567950280845096243597608978340032042488993797642926159386984722 (-14748008903125221918667/3875000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1732655863214355483701703825321689011576916959253049986006031541539501188495030857385518162056616147409104175852208247212997055703175630529508852890487156041086064327876094332264287569726470480769246312085734244190186543384210304608365248693207334 (-104099606853287021226297/27125000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1783145781983876074113005158650097816477796362006046667176944866087361398423208081195761601975956829428240150600908951925754113960146454937989989264590002807834818483870561799274260993293821962198800887422924335799254236551982323394298682672496913 (-7201618526399955237727/1937500000000000000000:ℚ) true))))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2169885826455534229867900493844904217924480024163792347186114663742643173297768976725226320380472161361861333392239041548428787178099274849112749954776394611355498240982115017201942113848275551387988374992851664789977723859578235255638184983609617 (-3745880363119226377097/968750000000000000000:ℚ) true))
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2516638361405702059537951312402058457705594429777400367622723416410234340632537049017006446297959910189876397822747624240418638353896846374845444549351500359525931599260767227914420268110873342422652140867382903795058065174182027470600058162671890 (-6476918297186954020241/1695312500000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1716394842095591031826337572211543277691316871511375082434022159600998524348687328950465255298276270298070289208474774421338293416606543523581354679759817240098562575796779896304237360030109524781208407425886687305746310598733693714098966645608723 (-209595184796671235872629/54250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1359642603672996248195229576094744390460200558305824260927802874675818864737715361627463097955209457800746920504124548963343855555613759338177139724651810776783987985651084992505883576012212155506119569319294629982138992063327303723691520582566161 (-8144273470924750636739/2170000000000000000000:ℚ) true))))))))

private theorem cap_checked : ∀ j,ClippedCapPowers.Valid (model.capPower j) (model.caps j) (63/20:ℚ) := by
  decide +kernel

private def supportIndex {n : ℕ} (start : ℕ) (bound : start+n≤484) (j : Fin n) :
    Fin 484 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le bound⟩

private theorem supportThrough64 : ∀ j : Fin 64,((model.core.support (supportIndex 0 (by decide) j)).witness).Valid supportGrid310SharedP127D40N64 (127/87:ℚ) := by
  decide +kernel

private theorem supportThrough128 : ∀ j : Fin 64,((model.core.support (supportIndex 64 (by decide) j)).witness).Valid supportGrid310SharedP127D40N64 (127/87:ℚ) := by
  decide +kernel

private theorem supportThrough192 : ∀ j : Fin 64,((model.core.support (supportIndex 128 (by decide) j)).witness).Valid supportGrid310SharedP127D40N64 (127/87:ℚ) := by
  decide +kernel

private theorem supportThrough256 : ∀ j : Fin 64,((model.core.support (supportIndex 192 (by decide) j)).witness).Valid supportGrid310SharedP127D40N64 (127/87:ℚ) := by
  decide +kernel

private theorem supportThrough320 : ∀ j : Fin 64,((model.core.support (supportIndex 256 (by decide) j)).witness).Valid supportGrid310SharedP127D40N64 (127/87:ℚ) := by
  decide +kernel

private theorem supportThrough384 : ∀ j : Fin 64,((model.core.support (supportIndex 320 (by decide) j)).witness).Valid supportGrid310SharedP127D40N64 (127/87:ℚ) := by
  decide +kernel

private theorem supportThrough448 : ∀ j : Fin 64,((model.core.support (supportIndex 384 (by decide) j)).witness).Valid supportGrid310SharedP127D40N64 (127/87:ℚ) := by
  decide +kernel

private theorem supportThrough484 : ∀ j : Fin 36,((model.core.support (supportIndex 448 (by decide) j)).witness).Valid supportGrid310SharedP127D40N64 (127/87:ℚ) := by
  decide +kernel

private theorem support_checked : ∀ j,((model.core.support j).witness).Valid supportGrid310SharedP127D40N64 (127/87:ℚ) := by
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
  by_cases h484 : j.val<484
  · let offset : Fin 36 := ⟨j.val-448,by omega⟩
    have atIndex : supportIndex 448 (by decide) offset=j := by
      apply Fin.ext
      change 448+(j.val-448)=j.val
      omega
    have valid := supportThrough484 offset
    rwa [atIndex] at valid
  omega

private def packedTree0 : ClippedChartTree 484 39 4 :=
  .split 1 false
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3355843792314277259850781596598101764742539759561574423853291520454775175498133017832552280775017663927252473522279997268061428350622460746716480541143926012576930762170046559136629600059500945007569268398247506651270468199640329995794905064358144 (-104842215748409491792617/27125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3355843792314277259850781596598101764742539759561574423853291520454775175498133017832552280775017663927252473522279997268061428350622460746716480541143926012464964562373078400107911090622277809237417818649371461354635156201990348205333938830655744 (-104842216646992396378809/27125000000000000000000:ℚ) true)))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3344572295323435226212677845100308739055568296098617839088144037154306001551879738202850162468953814855472774693611993877856626309481893173262767073803633499644534618125457285928787079158206968353691574642487289727917844426708907164634718002299136 (-104490073868644279562049/27125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3344572295323435226212677845100308739055568296098617839088144037154306001551879738202850162468953814855472774693611993877856626309481893173262225261382132047579932502862959458955896426186721570173131922363415385872552009063454324864567758584889600 (-104490073726532140968183/27125000000000000000000:ℚ) true)))

private theorem packedTree0OK : packedTree0.check model ((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 true false)=true := by
  decide +kernel

private def packedTree1 : ClippedChartTree 484 39 4 :=
  .leaf (decodeClippedLeaf 16 3315913794417270411927979450321687417554555419105636064966746770376046012726034081957214637325353721818346742460264206711130078583839360859211460522478497547289254761714515355684769530526934330750189178836541090672712672337740932103846486457270528 (-51797368732465645597071/13562500000000000000000:ℚ) true)

private theorem packedTree1OK : packedTree1.check model ((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree2 : ClippedChartTree 484 39 4 :=
  .split 2 true packedTree0 packedTree1

private theorem packedTree2OK : packedTree2.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree0OK,packedTree1OK⟩

private def packedTree3 : ClippedChartTree 484 39 4 :=
  .leaf (decodeClippedLeaf 16 3320189189827589359587307187579421535539308190275549993210905888130876096795996706064464425313969714646007443211151828535319047884425226901886480334442444596128502810838572601432817553398445697333795156633803855858717949301932491961885504053788928 (-12966038176458901966287/3390625000000000000000:ℚ) true)

private theorem packedTree3OK : packedTree3.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree4 : ClippedChartTree 484 39 4 :=
  .split 1 true packedTree2 packedTree3

private theorem packedTree4OK : packedTree4.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree2OK,packedTree3OK⟩

private def packedTree5 : ClippedChartTree 484 39 4 :=
  .split 1 false
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3338746560510539802474465402764280663946853221017166772576861790358649337045606016660048394187675936042472007849052431492379863047252724924253878489648033487407488749300211996575322719499031717135015553780988849642789555490477411681843357979312256 (-20861613462846551937807/5425000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3338746560510539802474465402764280663946853221017166772576861790358649337045606016660048394187675936042472007849052431492379863047252724924253878489648033488140299433974810544135334937011516548935929627255411111466312615224549565922455959377870976 (-10430806736905448792139/2712500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3355308371592861833365378379758791453339395258515148521040746824550853774477104569056341474520926432876869835091526508729359668029361910062460951262843354643639577997069143513152563705195557180423975437027315397281006703770907072639122639562272896 (-104825487805765827211827/27125000000000000000000:ℚ) true))

private theorem packedTree5OK : packedTree5.check model (((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true false)=true := by
  decide +kernel

private def packedTree6 : ClippedChartTree 484 39 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 3352910673418682338198325132945248300017081945596382589701525879183559446189562784996444985820004461326409071174710803030861699635799137222379624430427818734776575350540315925239024773849333428917468162419908385240048259503975402170426959377358976 (-104750579746625539116063/27125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3348172033333797441520449425614063094579927103048624993716834965572509568184361608125796349149433968183205422432851944478988886780135578298627793521137153685180343286503475741260223064157565450339941066853863725218286301642983862117517055345639686 (-52301268028601240019477/13562500000000000000000:ℚ) true))

private theorem packedTree6OK : packedTree6.check model (((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true true)=true := by
  decide +kernel

private def packedTree7 : ClippedChartTree 484 39 4 :=
  .split 0 true packedTree5 packedTree6

private theorem packedTree7OK : packedTree7.check model ((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false true).bisect 1 true false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree5OK,packedTree6OK⟩

private def packedTree8 : ClippedChartTree 484 39 4 :=
  .leaf (decodeClippedLeaf 16 3307023533939976728795950272089786348924641947349342363987109627876682056447560614768321054236434442805464930545363089878602123620486593455952639681527532215241255481863795345298604514850274152428219148370234837512439862594392985189831325083238663 (-41326795366489100635297/10850000000000000000000:ℚ) true)

private theorem packedTree8OK : packedTree8.check model ((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false true).bisect 1 true false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree9 : ClippedChartTree 484 39 4 :=
  .split 2 true packedTree7 packedTree8

private theorem packedTree9OK : packedTree9.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false true).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree7OK,packedTree8OK⟩

private def packedTree10 : ClippedChartTree 484 39 4 :=
  .leaf (decodeClippedLeaf 16 3308389044317491177260077575756210880937965238954155242135834561158669515909365877480125840362534852772777542941963733911275375711914290700631207493807957259344870684641329225294921226485712784741788044454498366767775012671180644932111712204964103 (-103359647680894475271081/27125000000000000000000:ℚ) true)

private theorem packedTree10OK : packedTree10.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false true).bisect 1 true true)=true := by
  decide +kernel

private def packedTree11 : ClippedChartTree 484 39 4 :=
  .split 1 true packedTree9 packedTree10

private theorem packedTree11OK : packedTree11.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree9OK,packedTree10OK⟩

private def packedTree12 : ClippedChartTree 484 39 4 :=
  .split 0 false packedTree4 packedTree11

private theorem packedTree12OK : packedTree12.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree4OK,packedTree11OK⟩

private def packedTree13 : ClippedChartTree 484 39 4 :=
  .leaf (decodeClippedLeaf 16 3288842098617611259224233176013195906433641139647182266603401247950503355681577943606133606223837726251269856111723405932152907330250140291365397376035322371586316043697465061915281007320097057008577161105322627338157730648658491097081231911600258 (-51374484107741588400447/13562500000000000000000:ℚ) true)

private theorem packedTree13OK : packedTree13.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true true)=true := by
  decide +kernel

private def packedTree14 : ClippedChartTree 484 39 4 :=
  .split 0 true packedTree12 packedTree13

private theorem packedTree14OK : packedTree14.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree12OK,packedTree13OK⟩

private def packedTree15 : ClippedChartTree 484 39 4 :=
  .leaf (decodeClippedLeaf 16 3355519299643164086130991452847147336278854113449626725564055272359955201814036000093619714049298113863591739866976667512846971688966832407351123970091846732135711782779449119051063040376059859202317291094229846357666290555567191819860997833048330 (-104832075584505268644843/27125000000000000000000:ℚ) true)

private theorem packedTree15OK : packedTree15.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false true)=true := by
  decide +kernel

private def packedTree16 : ClippedChartTree 484 39 4 :=
  .split 2 false packedTree14 packedTree15

private theorem packedTree16OK : packedTree16.check model (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree14OK,packedTree15OK⟩

private def packedTree17 : ClippedChartTree 484 39 4 :=
  .split 0 true
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 3357574376481991858282737232925422373879363166870837313162438077681872736282324267457377610196146726059730881205094633502192828474100168559330698289573336627850344508349142793482369059309544056832178458664300056904642276359733755631928763050443013 (-26224070525057030811/6781250000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3324600341844253578340552322072908430168203762991209968875256234504239325036801088636712408323726933799807719909562424694653244869805321319616053030494799031343514625604123195903617151546861225211562898273792257684677441438025674129304059241644293 (-103866117577806899503197/27125000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3300440302268733316184154210847993342683009537068209685663712346219447017338265245711047336237649459051200730321791537178701379797670272563213185746394531732978170407754812484243812169432247488080836988862205111381703774876153437253615926469156994 (-20622263572386112772841/5425000000000000000000:ℚ) true))

private theorem packedTree17OK : packedTree17.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 2 false false)=true := by
  decide +kernel

private def packedTree18 : ClippedChartTree 484 39 4 :=
  .split 0 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3296646931370503341247642978885783696017988950608364538468177911783649231613740759874229514406679137410290906604110247068526150439922937073987990579907612133755908275564397863566946380626897141333878416317016064027197021267231397223048811085246593 (-102992804940410397438603/27125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3357162079605202114205696521280732732707054289142717354689988342558345152370648885092659609925282719480500782798318880771510058719271020378640286394403776836196258374531307532433709283141328969499585035740889106747355178477770814056754334541365512 (-13110424966754692688253/3390625000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2692581580015061890208588191289337825600406224777387208072551035078428433533129180486252974395063243121255814568319241392505135203743058060558453307302119789628037570185928650698303730113838792250478328281590386702033980882651551436043959881519234 (-20917014599291546350239/5425000000000000000000:ℚ) true))

private theorem packedTree18OK : packedTree18.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 2 false true)=true := by
  decide +kernel

private def packedTree19 : ClippedChartTree 484 39 4 :=
  .split 2 false packedTree17 packedTree18

private theorem packedTree19OK : packedTree19.check model (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree17OK,packedTree18OK⟩

private def packedTree20 : ClippedChartTree 484 39 4 :=
  .split 1 false packedTree16 packedTree19

private theorem packedTree20OK : packedTree20.check model ((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree16OK,packedTree19OK⟩

private def packedTree21 : ClippedChartTree 484 39 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 3255582693799691259971044775036291414375431842779904530278655373613900945691889635977273513796463096362767808974273339467214246827585846013901530376190391545854444860096028790841224171238508500651408580553482476970298419308440386432590257980784906 (-3178434047157152270211/847656250000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3354341874157133125849491288488279544338908205171974036185040140055910370926669017344485740521021008213590305010195113976229508539140361812366654044613876887372877933735763621444432050428148682422170442426970491872597767124404576205701393395216650 (-209590586427452440290861/54250000000000000000000:ℚ) true))

private theorem packedTree21OK : packedTree21.check model ((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree22 : ClippedChartTree 484 39 4 :=
  .split 2 true packedTree20 packedTree21

private theorem packedTree22OK : packedTree22.check model (((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree20OK,packedTree21OK⟩

private def packedTree23 : ClippedChartTree 484 39 4 :=
  .leaf (decodeClippedLeaf 16 3343126273881029277055652788677979805837784376749757365813611673466003307436720757472972890553896911207438492013469359817868404456310373297122996604192613534858596383481687746575050905053402351494338278852415243034099113940793625552174578596659466 (-13055612239959916353939/3390625000000000000000:ℚ) true)

private theorem packedTree23OK : packedTree23.check model (((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree24 : ClippedChartTree 484 39 4 :=
  .split 1 true packedTree22 packedTree23

private theorem packedTree24OK : packedTree24.check model ((tailRatioRanges (1:ℚ)).bisect 0 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree22OK,packedTree23OK⟩

private def packedTree25 : ClippedChartTree 484 39 4 :=
  .split 2 false
  (.leaf (decodeClippedLeaf 16 3344415544890399385371030177842084659059844104066293636010065736038553185812565550385398564142456661711937293204880208773906754051292908389744533127471998866704353495504177640090623265222407232747803048112537339865051554353194985345203347415974155 (-26121294298501231052787/6781250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3318965739413812923782032954101090590392063205257629283386368611387542089886450290640174697338422871016963294825467459042679252223326867830586184995622509613947381445218338673984477049687782062106823427474426198534066112429123196812863802043613454 (-20738016402407731893003/5425000000000000000000:ℚ) true))

private theorem packedTree25OK : packedTree25.check model (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 true false).bisect 0 true false)=true := by
  decide +kernel

private def packedTree26 : ClippedChartTree 484 39 4 :=
  .split 2 false
  (.leaf (decodeClippedLeaf 16 3310588238827635111398795242540232227578121060986166716638396932067777775112227339944452775472652513901276619069697332889511898358644784581680725482394671665564680234861350551387097275043898208474195208941282134906982958507473314437594194496536849 (-20685671194523903903649/5425000000000000000000:ℚ) true))
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3306804531340946660551515878028863717623248279766271366283184702426781143907903246026635801298525183837449746560019460902945247367499307189485851949879082155265323297121842069879624279073720895334159312782378119776207798293083853757205803892891922 (-10331014433587712137521/2712500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2811179093093714394910987489005033445778721869800342891070314158841982913894325157141468424088515981304497868061209359368361761799831436878857942059419026548548592181006199628748307545505352252393146728130749753424442963027440526094191904726777985 (-104480919363012864188589/27125000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2600053554957420387326214964096762899913911390581175733900892778191248381022139768363040768858480141251527880612802009438150026398614717173603428249302665045509038759311818455007003876245492471418003470769150665373306346974621473981036985998287121 (-20742974158524972033899/5425000000000000000000:ℚ) true)))

private theorem packedTree26OK : packedTree26.check model (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 true false).bisect 0 true true)=true := by
  decide +kernel

private def packedTree27 : ClippedChartTree 484 39 4 :=
  .split 0 true packedTree25 packedTree26

private theorem packedTree27OK : packedTree27.check model ((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree25OK,packedTree26OK⟩

private def packedTree28 : ClippedChartTree 484 39 4 :=
  .split 0 true
  (.leaf (decodeClippedLeaf 16 3294625689495536621591530894092062433523263844808220166766133092943174364330838300367707368959422184069248200641276169491487559802936987136578990227140915687796116121701424859280825843653339380782852544318318021589896244705369685982120996955873550 (-6433103877901294476937/1695312500000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3278412073791881339101731072111763531799585515478831477989754254356814027389813731178378778180423237844522060293121671191838553319989454102890775822493704975317384425898179055060139386120883132683167276027509047812981913002410354283136568006897937 (-41577383116812454806703/10850000000000000000000:ℚ) true))

private theorem packedTree28OK : packedTree28.check model ((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree29 : ClippedChartTree 484 39 4 :=
  .split 2 true packedTree27 packedTree28

private theorem packedTree29OK : packedTree29.check model (((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree27OK,packedTree28OK⟩

private def packedTree30 : ClippedChartTree 484 39 4 :=
  .split 0 false
  (.leaf (decodeClippedLeaf 16 3357811273322878438722103186031024534736919550921549213126721852188094961845369221698151268694561000361324748488308883794312930532074891137161466311374374957536954437129091362088501103462191702571483097656827639080978978452210222820098898068324628 (-20489000642057544143/5297851562500000000:ℚ) true))
  (.split 1 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3297894787758981105348146284412172735313005765001496954842397069328822391847832076916866227676994404034708901922300694727005215940506162344486524742793279399331281893246764351558501908962386554941905051613373460689888528146635383195144597277065493 (-10356378993373799781313/2712500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1703627730304998829676441379704766798564330267530744553425694782033700488802565662791717685619585404204067253672545475582548130261318191015146767482267486699627426478267980084628220288671345176475160294021458467797365857565598231170186171767558423 (-4179006209764907350829/1085000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3025223085703235860527303689813337626067664311056502044206419992535347126166492109824713224489507129389481044665692809991355972214135253528009427377783185680283794450134867439208841131072698041302174316273789489124390450064142905616561398884942101 (-52447411387374816009079/13562500000000000000000:ℚ) true)))

private theorem packedTree30OK : packedTree30.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 2 false false)=true := by
  decide +kernel

private def packedTree31 : ClippedChartTree 484 39 4 :=
  .split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2954943776396565255575896570152402183735763584145381812410938870857397092197344736367399939878337042165414324647860834810708447364044958077631190902895016108080388429951510527992043315382295733153873280159518643186514352536608717383423702527213699 (-209431424758823024318629/54250000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2669663119517558071759947270479016890383829649178176628053219877978322779682520631358929902257824078351057090295172441493636795179947343439736982027050572446467026932621928002425805983191333482562988497901108230703951623726929822150366942168776833 (-5922483430840723961279/1550000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1594855849056371983412553503733085762332983570308231519395051924860337310372677708166216935985248521252696398919802715826086457921518049356224800570531746130823022609453732679200569538200833135104764678426507230060064647014071416125936393066963075 (-12936141495092130025211/3390625000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 2859119876830021668943892936989571587331395309388220893607042283039805670269938192219824702322542523033430630775019455571026098205432379452774941492387116968009128628634163942509380913700443316991211126738645459296594231034481291941933176155152515 (-52073641274929020061503/13562500000000000000000:ℚ) true))

private theorem packedTree31OK : packedTree31.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 2 false true).bisect 0 true false)=true := by
  decide +kernel

private def packedTree32 : ClippedChartTree 484 39 4 :=
  .split 0 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3102648865525277211108219214507287557065716342380199675185620378044891528711186807684062776367045295237011736500833587179459382472378023576577767817669648643276267864515440151716986309018138537311607521606547083126829802890858390836847585257582876 (-207566445971234264533163/54250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2034001069208739155860276234482780590348916788190127978513507043600055962752383582306645596806536224521882065579085158613180590078354213849379637138560024724743162271887973870451126784355729100430975825502482592788001529518672967320458186262069533 (-52218082004037174765747/13562500000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2240545134444085330436154714519049526690671558551863529297930066422149177421705797612904919838077673642974252653494788879698822805049116444742308428669947627716054418577718709341780257452459309255853998457164711860443244183324376814171200924254337 (-416517028571346238395571/108500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1369311979961681675382471946712934553552911449249035723437470362548916095403752556173418256625214323573195412166004521999860471532819736650560119729903853123601046032752340329369385623304954052860748839914044879290453347423146516755942263202480415 (-20766374023007493725843/5425000000000000000000:ℚ) true)))

private theorem packedTree32OK : packedTree32.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 2 false true).bisect 0 true true).bisect 1 true false)=true := by
  decide +kernel

private def packedTree33 : ClippedChartTree 484 39 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 2941117674516919940300659512785499294449091830844017088785304179963227255592938695127676923976881658063732757498217152922260813934053633848484206097509477795343754653285532056037749006859269999852915773239683363034010718067065910726890978505470083 (-104116959747041012945281/27125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2421143278300880067035524732625465739604217132476301363573111258545111978026910264754240509120340828428623789524462966808353232317184478725470958538862846361345052272313657129374959522581304524545546759012216123343707919214579366746923258966524192 (-29870466951750296320343/7750000000000000000000:ℚ) true))

private theorem packedTree33OK : packedTree33.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 2 false true).bisect 0 true true).bisect 1 true true)=true := by
  decide +kernel

private def packedTree34 : ClippedChartTree 484 39 4 :=
  .split 1 true packedTree32 packedTree33

private theorem packedTree34OK : packedTree34.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 2 false true).bisect 0 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree32OK,packedTree33OK⟩

private def packedTree35 : ClippedChartTree 484 39 4 :=
  .split 0 true packedTree31 packedTree34

private theorem packedTree35OK : packedTree35.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree31OK,packedTree34OK⟩

private def packedTree36 : ClippedChartTree 484 39 4 :=
  .split 2 false packedTree30 packedTree35

private theorem packedTree36OK : packedTree36.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree30OK,packedTree35OK⟩

private def packedTree37 : ClippedChartTree 484 39 4 :=
  .split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3302011322934823529976051007101561296114707805649760266887447369152966647578755623668288127300949932681947533442648454500016703074979826608932135594512021891734227527937665099183860683729052987624144523327316112088462956436061096193948970731421974 (-51580198018584929039351/13562500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3087251169947051451419373951950485007680792988160481826429493459158772515835006374810755062187934805379077295102880272381828295884330641333129005824310391305498210888595143184510854293366227090520533367392259338670106521510515988955399592085238041 (-41620382896403777371057/10850000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2738407483158097880769207608158826860577640870256792446100929695651025650110434424595101510762512196771023019091186266414897307917834026779593447022655022696426044847450093618325709747990406527146755319349743748112302351154370201715165909205942403 (-7329453272790171017203/1937500000000000000000:ℚ) true))

private theorem packedTree37OK : packedTree37.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true false).bisect 2 true true).bisect 2 false false).bisect 0 true false)=true := by
  decide +kernel

private def packedTree38 : ClippedChartTree 484 39 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 3319332245785239121312407446765353725185216441144480622800700834922735846532884230575185028307659131051578796537691616016227258781049840703939888022900696608400024932505889702224494191840087388740693332663511815880404649020513055514808775618015520 (-82961225178619373195193/21700000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3172287211944587912889585972355446272378876167106859594541749258904687100819066552098252131611531415806963158730475970006612045691148898711997793699105765707453189603584107455116409098711111703673645513831525951753219861433129351355696272697315612 (-206932038433204273094281/54250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2825369252933235973467324816818169408281330425604499970860864078100554962553388283089199500850596043050254178516932736444544439281788684553869229215798744086626383287376116895889794995376344650403140847572237877496666083518235258421078519773581599 (-82912491286475965614981/21700000000000000000000:ℚ) true)))

private theorem packedTree38OK : packedTree38.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true false).bisect 2 true true).bisect 2 false false).bisect 0 true true)=true := by
  decide +kernel

private def packedTree39 : ClippedChartTree 484 39 4 :=
  .split 0 true packedTree37 packedTree38

private theorem packedTree39OK : packedTree39.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true false).bisect 2 true true).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree37OK,packedTree38OK⟩

private def packedTree40 : ClippedChartTree 484 39 4 :=
  .split 1 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3325173165959128034145322019414878901163258525803542723588932756524201905227539335364329195434769016084471088842776077250852099622192711821495461834414680742833362343948897175246816505090692684970695352477372900107000256767887882660464073317167387 (-207768028520676302097591/54250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2437272111242898409139670243245872458052772037744228986626921493576601334595084501966331795334851859991858791961120217818544036689784578656979559005427374505046875962706204992935071135431138931265198702944724057325899291448268390567097998113227035 (-20961721223524475533051/5425000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2718000389643307964981807088269169097046784964286746780227979051581369846160209988552236871725121810047895040992666670490042861436483641673460397487373151778491089892689933518517899371006597366918360629589199126039565802360652467961806073942175875 (-6436330936982309037723/1695312500000000000000:ℚ) true))

private theorem packedTree40OK : packedTree40.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true false).bisect 2 true true).bisect 2 false true).bisect 0 true false)=true := by
  decide +kernel

private def packedTree41 : ClippedChartTree 484 39 4 :=
  .split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2807199148026020070841468940336077199770194738209807906496135848762577546853158586200906287278419487355189823534790099624516105240105843143338909113490948545437338497647225331283972383401229658598810643244656888134957356750218691042369001516130589 (-209246034339107785850961/54250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2391454699399492615724106107370300843656534705673251646187617469831751900794479071962124935695110163963159909873363264077561975073975901345109715505270093696444795769075751941708133635923187949819621363859603234399332334807407337079770983509246239 (-104902597570718834306421/27125000000000000000000:ℚ) true)))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2812905900456379275822947184515806260445738805004559918737842790669260052884355212706090404660837371474058389417010965830506382648537531792308692382365610800502119247489964780822060321463298104890387733814699265296787404387310220545722055026667804 (-208939082512318475244597/54250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2382206007099499570592612762547671546830762863365804492931433639076407708733844241370198602914260234114736322228350245676488937423217120874599424479536799071416573741312455486939003118425219962206260327845449349173554895858901329255450379539378462 (-418354363668054568386013/108500000000000000000000:ℚ) true)))

private theorem packedTree41OK : packedTree41.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true false).bisect 2 true true).bisect 2 false true).bisect 0 true true)=true := by
  decide +kernel

private def packedTree42 : ClippedChartTree 484 39 4 :=
  .split 0 true packedTree40 packedTree41

private theorem packedTree42OK : packedTree42.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true false).bisect 2 true true).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree40OK,packedTree41OK⟩

private def packedTree43 : ClippedChartTree 484 39 4 :=
  .split 2 false packedTree39 packedTree42

private theorem packedTree43OK : packedTree43.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true false).bisect 2 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree39OK,packedTree42OK⟩

private def packedTree44 : ClippedChartTree 484 39 4 :=
  .split 2 true packedTree36 packedTree43

private theorem packedTree44OK : packedTree44.check model (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree36OK,packedTree43OK⟩

private def packedTree45 : ClippedChartTree 484 39 4 :=
  .leaf (decodeClippedLeaf 16 3218719357415456325071632511778064520372454126139965130423115790530022696499449574228123029268486671517637881791439969820714731646710101071636272782793684819755043229563100205166138017015577009802159822402388315908576599416053216670188621235290386 (-20957968836426982871639/5425000000000000000000:ℚ) true)

private theorem packedTree45OK : packedTree45.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true true).bisect 2 true false).bisect 2 false false).bisect 0 false false)=true := by
  decide +kernel

private def packedTree46 : ClippedChartTree 484 39 4 :=
  .split 1 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3325200332908555522387020012130399558898561070995174987168100438318668624932062575180627827342556283402765979103221739540559314587987091653335729647105433910485563174214385262607402927749281182738420276439219040406356877098963028148619020218769683 (-2077697245253837515611/542500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1866493383748667558475162116366349468435742332990465114289264185771476512985799231645708349669739098549910116083931025603815523415633162944713847315909219366433953251763981100985603203306595655774763249024817026747638226140517419537324685225492755 (-104115560975975484015379/27125000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3112567328618735044384728767061251597507247452329579915605787227220300237802674234685364972499951539216346408747624614169851955176155869201518003371851570622994558745474158351220646551711409665042824086468665100566616819868001809498126501664964737 (-20412995349369823213/5297851562500000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1455772450495510649909058075205963846055702587923043288549372302858213363916816869469552134776622360968094870244830352594339090489771684093926261958623192319839950390854312137325045950196870223302182548334221739182343847617650683368123989155279123 (-418497614544725134578051/108500000000000000000000:ℚ) true)))

private theorem packedTree46OK : packedTree46.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true true).bisect 2 true false).bisect 2 false false).bisect 0 false true)=true := by
  decide +kernel

private def packedTree47 : ClippedChartTree 484 39 4 :=
  .split 0 false packedTree45 packedTree46

private theorem packedTree47OK : packedTree47.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true true).bisect 2 true false).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree45OK,packedTree46OK⟩

private def packedTree48 : ClippedChartTree 484 39 4 :=
  .split 1 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2592293705255019416059289715747062237960963314693028620162857526336444023578989725272713473380603909355532852917508787962038210475670107726108679426262047991725509163245308713686569939245934983145434928452324786086980669477136256547823416692863265 (-209095299987886937721389/54250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2118096686748856852627374548617577376485931252141321426480070884824208860577428253682024959400667492951126786845071037216365585685882197727323411374876440369780131628917554371607974209438946649334063530652689943385234899087602914981793773199917346 (-7490555057447429444931/1937500000000000000000:ℚ) true)))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 1843683200344903491973681536515780208960874129977626821051641486632463225476052590996676257491473579050074378208514467724634890289777961035655143634620461083387390030819798032753416232198725183767240695607903460251497011354094697309568148946735393 (-104820401327997783794897/27125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1061099630744029943043178062327212840605251936976831228014011688009982349765597013653256636330966617823666434352619928682630144000332746191208476487148658790516568250975118227515921646737826108226620614908587801192880132079144266801773135247921442 (-417275626184996901694921/108500000000000000000000:ℚ) true)))

private theorem packedTree48OK : packedTree48.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true true).bisect 2 true false).bisect 2 false true).bisect 0 true false)=true := by
  decide +kernel

private def packedTree49 : ClippedChartTree 484 39 4 :=
  .split 1 true
  (.leaf (decodeClippedLeaf 16 924659084075481793809036923337230344934458160626688107204160574284174985958930094442179446407194898184637571285920713449050013046851803592280979916896765476409172759346506052726649413227824829531315576277713084739828700404183491798316010871251074 (-104274662899681845262407/27125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1106236306035860839414576295419467961400219049445445926395877930612681565545721430827164129317047108872039216430399130264706365567078863648444773696085120042426092583325193325798686178541558679675136224344540717667035800251537616454055263821816100 (-10479352692243738943303/2712500000000000000000:ℚ) true))

private theorem packedTree49OK : packedTree49.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true true).bisect 2 true false).bisect 2 false true).bisect 0 true true)=true := by
  decide +kernel

private def packedTree50 : ClippedChartTree 484 39 4 :=
  .split 0 true packedTree48 packedTree49

private theorem packedTree50OK : packedTree50.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true true).bisect 2 true false).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree48OK,packedTree49OK⟩

private def packedTree51 : ClippedChartTree 484 39 4 :=
  .split 2 false packedTree47 packedTree50

private theorem packedTree51OK : packedTree51.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true true).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree47OK,packedTree50OK⟩

private def packedTree52 : ClippedChartTree 484 39 4 :=
  .split 0 true
  (.leaf (decodeClippedLeaf 16 3353204482804631008305797069214508469935883163410392571503537802098863434263439817468467305060568661474837444254060733318374610478059246517929032699970611530950227008638411631547123847767588267142984659534609530500662955267176738849243098349367426 (-209519513870047405556277/54250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2821717056403076657976604535930115187706939768845282359622679894363678180336598451916579021334459326455365754351754830433609375498079424624551167815888455168137096736381847826593785525945611406013893213084775681728890422328284314906691803329757314 (-5128207021966017585383/1356250000000000000000:ℚ) true))

private theorem packedTree52OK : packedTree52.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true true).bisect 2 true true).bisect 2 false false).bisect 1 true false)=true := by
  decide +kernel

private def packedTree53 : ClippedChartTree 484 39 4 :=
  .split 0 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3301554381617652189919479337720164917918673843264283495664807130667471942763259948531000465743613955492156051138562302419866319792666945837854866655068697523688947186347101627475461033167799442118173240448112541546921839269133428999393469193863461 (-103299827079034756620857/27125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2890451756632075192900995621743525845632843182816635578407515483044158944083242938818045854046994178757783850264746671815383462055087885949114300669652501992950782275715707809949812790185493007693177023313722428081220707463910226481017923885195557 (-208346232527186071979191/54250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2676084339275626730328837817268160396182247320364017536546738203011132734639265722254098947384603140496138857502598744530836651414424786797678984398179323831943620796785469211674038493834245873181683522406636480611952918387765274633180408557601060 (-208294193188772138702587/54250000000000000000000:ℚ) true))

private theorem packedTree53OK : packedTree53.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true true).bisect 2 true true).bisect 2 false false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree54 : ClippedChartTree 484 39 4 :=
  .split 1 true packedTree52 packedTree53

private theorem packedTree54OK : packedTree54.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true true).bisect 2 true true).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree52OK,packedTree53OK⟩

private def packedTree55 : ClippedChartTree 484 39 4 :=
  .split 1 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2767024413161782001053450457339009209453232924753973007362037329284847509906036551079320366177068605823599635887438537812508269476526002271214212311350725443908367108643582526112103515683001914335454122580707754210509515813977984109734512895340837 (-1626625339199707712093/423828125000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1696031611613243023493556628035327975257193489197286924617280465363446757976163171857071563691602188710425386658718744573899180906491660009292781475921053393534599502139965339515318719470314790761110226770979945157210570202080198358647133241536805 (-41812454332193560723343/10850000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2536885083963994040328739987667393420918194139059227219074809770423260108261450715674080733328787965798001503071610379008654012321223773204327821317832829606825565548216597529801381271703015209876127004425568037304608669443758891865748150656540965 (-208783623756210005021011/54250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1835988155407772381959901157153897503401126279053161052885163696276528524473381600370834240074612056063379150882502763772219825761241894081827664303822378655405149940675683698521890233184540114056680653995320328098366494007295817109888270209753381 (-104694733055761972199413/27125000000000000000000:ℚ) true)))

private theorem packedTree55OK : packedTree55.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true true).bisect 2 true true).bisect 2 false true).bisect 0 true false)=true := by
  decide +kernel

private def packedTree56 : ClippedChartTree 484 39 4 :=
  .leaf (decodeClippedLeaf 16 1380332124064721861175335146231034536330915957791249277647297091043466077214602555683129154536387261991168478144558334990626055520241477294407015166242109724448230326270613913995437916832881586474617845242379568224370951540305070460830320056369444 (-20913005467191031276877/5425000000000000000000:ℚ) true)

private theorem packedTree56OK : packedTree56.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true true).bisect 2 true true).bisect 2 false true).bisect 0 true true)=true := by
  decide +kernel

private def packedTree57 : ClippedChartTree 484 39 4 :=
  .split 0 true packedTree55 packedTree56

private theorem packedTree57OK : packedTree57.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true true).bisect 2 true true).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree55OK,packedTree56OK⟩

private def packedTree58 : ClippedChartTree 484 39 4 :=
  .split 2 false packedTree54 packedTree57

private theorem packedTree58OK : packedTree58.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true true).bisect 2 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree54OK,packedTree57OK⟩

private def packedTree59 : ClippedChartTree 484 39 4 :=
  .split 2 true packedTree51 packedTree58

private theorem packedTree59OK : packedTree59.check model (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree51OK,packedTree58OK⟩

private def packedTree60 : ClippedChartTree 484 39 4 :=
  .split 0 true packedTree44 packedTree59

private theorem packedTree60OK : packedTree60.check model ((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree44OK,packedTree59OK⟩

private def packedTree61 : ClippedChartTree 484 39 4 :=
  .split 2 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2937965188365256465017234217261156196962951304470457889294926632740331735327913426243011702298559214604575608031972294206494009790821657607898938911260614390539034655752699488387509424062587531536037288773060038754505297216865497004406819858497806 (-20887461482567272355053/5425000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2479689070147917946725146581475346608994487222753693775440932857901910937420248598884146537798470104348674822621508411751787704520421473918424411221587837817001729270946129987735590533784065594107775907760577141198376763412885349535928796991275278 (-1470818608872014492617/387500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2428538080260012394660700943696293105979555745409936312245613324038017317642168790760784722294455063888541141698176477362062041042441792012762665262343019945449597934152896223272831890392845733765858401662061087309777764151379118885534935345942659 (-205664182401393569707223/54250000000000000000000:ℚ) true))

private theorem packedTree61OK : packedTree61.check model (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true true).bisect 0 true false)=true := by
  decide +kernel

private def packedTree62 : ClippedChartTree 484 39 4 :=
  .split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2920798463348601222983680132028929338933224119114805988720488704014817032807096153790477722909079430688479664321932721783020751819309126480505749738110934498606212254256599906042252653524046747746209307251323744811299254070648629975829181358227730 (-14799332736549183785471/3875000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2176498960003999728846744455696949934783438396748888677727781008069547547679754301586570695516501600621570900368826103627657664390032462824906481462893528923898221710480072557066488191200197270437001320978960730674963809989167886794247099185713446 (-419332309726773547536251/108500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2172609007084218274788897412167530512168106065849194756139549640683579035658528160616572023784038303421232728350908168988205397299018340416606498327101666394453086959469316630200174806077608554760681468552369618742966212497354836644747371417518353 (-102962187455734123806173/27125000000000000000000:ℚ) true))

private theorem packedTree62OK : packedTree62.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true true).bisect 0 true true).bisect 2 true false).bisect 2 false false)=true := by
  decide +kernel

private def packedTree63 : ClippedChartTree 484 39 4 :=
  .split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2272711636068297211345041851088968251887947918228017423796806712863613896948883879929348885496280749355567560406192465883061681392721556883573171563072673823305695372867671909395707355567950280845096243597608978340032042488993797642926159386984722 (-14748008903125221918667/3875000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1732655863214355483701703825321689011576916959253049986006031541539501188495030857385518162056616147409104175852208247212997055703175630529508852890487156041086064327876094332264287569726470480769246312085734244190186543384210304608365248693207334 (-104099606853287021226297/27125000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1783145781983876074113005158650097816477796362006046667176944866087361398423208081195761601975956829428240150600908951925754113960146454937989989264590002807834818483870561799274260993293821962198800887422924335799254236551982323394298682672496913 (-7201618526399955237727/1937500000000000000000:ℚ) true))

private theorem packedTree63OK : packedTree63.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true true).bisect 0 true true).bisect 2 true false).bisect 2 false true)=true := by
  decide +kernel

private def packedTree64 : ClippedChartTree 484 39 4 :=
  .split 2 false packedTree62 packedTree63

private theorem packedTree64OK : packedTree64.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true true).bisect 0 true true).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree62OK,packedTree63OK⟩

private def packedTree65 : ClippedChartTree 484 39 4 :=
  .split 2 false
  (.leaf (decodeClippedLeaf 16 2169885826455534229867900493844904217924480024163792347186114663742643173297768976725226320380472161361861333392239041548428787178099274849112749954776394611355498240982115017201942113848275551387988374992851664789977723859578235255638184983609617 (-3745880363119226377097/968750000000000000000:ℚ) true))
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2516638361405702059537951312402058457705594429777400367622723416410234340632537049017006446297959910189876397822747624240418638353896846374845444549351500359525931599260767227914420268110873342422652140867382903795058065174182027470600058162671890 (-6476918297186954020241/1695312500000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1716394842095591031826337572211543277691316871511375082434022159600998524348687328950465255298276270298070289208474774421338293416606543523581354679759817240098562575796779896304237360030109524781208407425886687305746310598733693714098966645608723 (-209595184796671235872629/54250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1359642603672996248195229576094744390460200558305824260927802874675818864737715361627463097955209457800746920504124548963343855555613759338177139724651810776783987985651084992505883576012212155506119569319294629982138992063327303723691520582566161 (-8144273470924750636739/2170000000000000000000:ℚ) true)))

private theorem packedTree65OK : packedTree65.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true true).bisect 0 true true).bisect 2 true true)=true := by
  decide +kernel

private def packedTree66 : ClippedChartTree 484 39 4 :=
  .split 2 true packedTree64 packedTree65

private theorem packedTree66OK : packedTree66.check model (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true true).bisect 0 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree64OK,packedTree65OK⟩

private def packedTree67 : ClippedChartTree 484 39 4 :=
  .split 0 true packedTree61 packedTree66

private theorem packedTree67OK : packedTree67.check model ((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree61OK,packedTree66OK⟩

private def packedTree68 : ClippedChartTree 484 39 4 :=
  .split 1 true packedTree60 packedTree67

private theorem packedTree68OK : packedTree68.check model (((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree60OK,packedTree67OK⟩

private def packedTree69 : ClippedChartTree 484 39 4 :=
  .split 1 false packedTree29 packedTree68

private theorem packedTree69OK : packedTree69.check model ((tailRatioRanges (1:ℚ)).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree29OK,packedTree68OK⟩

private def packedTree70 : ClippedChartTree 484 39 4 :=
  .split 0 false packedTree24 packedTree69

private theorem packedTree70OK : packedTree70.check model (tailRatioRanges (1:ℚ))=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree24OK,packedTree69OK⟩

private theorem tree_checked : tree.check model (tailRatioRanges (1:ℚ))=true := by
  rw [show tree=packedTree70 from rfl]
  exact packedTree70OK

private theorem numeric310Signed323TailsG2S2Grouped4Support16 (p : ℝ) (hL : (63/20 : ℝ)≤p) (hU : p≤(127/40 : ℝ)) (X : Matrix3)
    (chart : ChartFacts model.core.parameters p X model.core.orders model.core.signs)
    (mainPos : ∀ i,0<signedPair X model.core.signs i (model.core.orders i 0))
    (bank : ∀ j,(model.bank j).eval (chartPoint p X)≤(model.bank j).bound)
    (ranges : (tailRatioRanges (1:ℚ)).Contains X model.core.orders model.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(63/20 : ℝ) by norm_num).trans_le hL
  have hCore : ChartReplayFacts model.core p (63/20:ℚ) (127/40:ℚ) (127/87:ℚ) supportGrid310SharedP127D40N64 X := by
    refine ⟨chart,pPositive,by norm_num,by norm_num,(by simpa using hL),(by simpa using hU),by norm_num,by norm_num,
      by norm_num,by decide,supportGridValid310SharedP127D40N64,support_checked,(fun j => Fin.elim0 j),mainPos,?_⟩
    simp only [model,asRow,Row.eval]
    simp
  exact tree.sound ⟨hCore,cap_checked,bank⟩ ranges tree_checked




private theorem physical310Signed323TailsG2S2Grouped4Support16 (p K : ℝ) (hL : (63/20 : ℝ)≤p) (hU : p≤(127/40 : ℝ)) (X : Matrix3)
    (ordered : OrderedChart p (model.core.parameters.k:ℝ) (model.core.parameters.A:ℝ)
      (model.core.parameters.d:ℝ) X model.core.orders model.core.signs)
    (failure : tripleDeficit p K X<0) (cut : SmallRowCutAt p K)
    (hEscape : (1/4 : ℝ)*signedPair X model.core.signs 2 2≤signedPair X model.core.signs 2 0) : False := by
  have hA : (model.core.parameters.A:ℝ)≤3*(401523/500000) := by
    change (((256391473/108500000:ℚ):ℚ):ℝ)≤3*(401523/500000)
    norm_num
  have hk : (1:ℝ)<model.core.parameters.k := by
    change (1:ℝ)<(((74512619/65100000:ℚ):ℚ):ℝ)
    norm_num
  have hd : (0:ℝ)<model.core.parameters.d := by
    change (0:ℝ)<(((877/1250:ℚ):ℚ):ℝ)
    norm_num
  have firstEq : (1:ℝ)+(model.core.parameters.firstTail:ℝ)=(1246134953621/1000000000000 : ℝ) := by
    change (1:ℝ)+(((246134953621/1000000000000:ℚ):ℚ):ℝ)=(1246134953621/1000000000000 : ℝ)
    norm_num
  have secondEq : (1:ℝ)+(model.core.parameters.firstTail:ℝ)+(model.core.parameters.secondTail:ℝ)=(1417317224177/1000000000000 : ℝ) := by
    change (1:ℝ)+(((246134953621/1000000000000:ℚ):ℚ):ℝ)+(((42795567639/250000000000:ℚ):ℚ):ℝ)=(1417317224177/1000000000000 : ℝ)
    norm_num
  have chart := chartFacts_of_triangle_powers (a := (63/20 : ℝ)) (by norm_num) hL hk hd
    (hA.trans_lt (by norm_num)) (by rw [firstEq]; norm_num) (by rw [secondEq]; norm_num)
    (by rw [firstEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(1246134953621/1000000000000:ℚ)) (y:=(2:ℚ)) (p:=(63/20:ℚ)) ⟨1246134953621, 1000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    (by rw [secondEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(1417317224177/1000000000000:ℚ)) (y:=(3:ℚ)) (p:=(63/20:ℚ)) ⟨1417317224177, 1000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)) ordered
  obtain ⟨mainPos,small⟩ := ordered_chart_small_row_bank chart hk hd hA failure cut
  apply numeric310Signed323TailsG2S2Grouped4Support16 p hL hU X chart mainPos ?_ (RatioRanges.start_contains chart)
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
  · change rowOk (asRow (![(-1:ℚ),(0:ℚ),(1/4:ℚ),(-1:ℚ),(0:ℚ),(1/4:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
    have h : (asRow (![(-1:ℚ),(0:ℚ),(1/4:ℚ),(-1:ℚ),(0:ℚ),(1/4:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=tail310Escape (1/4:ℚ) model.core.orders model.core.signs 2 := by
      congr 1
      funext i
      fin_cases i <;> decide +kernel
    rw [h]
    exact tail310Escape.sound (1/4:ℚ) model.core.orders model.core.signs 2 (by simpa [model,signedPair,signValue,Rat.cast_div,Rat.cast_ofNat] using hEscape)


end HlawkaSchatten.MiddlePrimal
end


open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalConstruction HlawkaSchatten.MiddlePrimal HlawkaSchatten.DiagonalCutoff6

theorem solution :
  (∀ (p K : ℝ) (hL : (63/20 : ℝ)≤p) (hU : p≤(127/40 : ℝ)) (X : Matrix3)
    (ordered : OrderedChart p ((74512619/65100000:ℚ):ℝ) ((256391473/108500000:ℚ):ℝ)
      ((877/1250:ℚ):ℝ) X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,true,true],![true,false,true]])
    (failure : tripleDeficit p K X<0) (cut : SmallRowCutAt p K)
    (hEscape : (1/4 : ℝ)*signedPair X ![![true,true,true],![true,true,true],![true,false,true]] 2 2≤signedPair X ![![true,true,true],![true,true,true],![true,false,true]] 2 0),
False) :=
  @HlawkaSchatten.MiddlePrimal.physical310Signed323TailsG2S2Grouped4Support16

#print axioms solution
