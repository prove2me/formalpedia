-- Prove2me | solution 1 for Hlawka310.positive_310_noncyclic_tail_0_part_2
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-12-01T16:18:13.672651+00:00
-- url     : https://prove2.me/submissions/1bff265c-6955-4868-9a98-372e2eaa6cba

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

open scoped BigOperators

namespace HlawkaSchatten.LinearCertificate





private theorem sound {m n : ℕ} (rows : Fin m → Row n) (weights : Fin m → ℚ)
    (limit : ℚ) (goal : Row n) (x : Fin n → ℝ)
    (hweights : ∀ i, 0 ≤ weights i)
    (hrows : ∀ i, (rows i).eval x ≤ ((rows i).bound : ℝ))
    (hlimit : ∀ j, |x j| ≤ (limit : ℝ))
    (hcertificate : certificateBound rows weights limit goal ≤ goal.bound) :
    goal.eval x ≤ (goal.bound : ℝ) := by
  let c := combined rows weights
  have heval : c.eval x = ∑ i, (weights i : ℝ)*(rows i).eval x := by
    change (∑ j, ((∑ i, weights i*(rows i).coefficient j : ℚ) : ℝ)*x j) = _
    push_cast
    calc
      _ = ∑ j, ∑ i, ((weights i : ℝ)*((rows i).coefficient j : ℝ))*x j := by
        simp only [Finset.sum_mul]
      _ = ∑ i, ∑ j, ((weights i : ℝ)*((rows i).coefficient j : ℝ))*x j := Finset.sum_comm
      _ = _ := by simp only [Row.eval,Finset.mul_sum,mul_assoc]
  have hc : c.eval x ≤ (c.bound : ℝ) := by
    rw [heval]
    change _ ≤ ((∑ i, weights i*(rows i).bound : ℚ) : ℝ)
    push_cast
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hrows i)
      (show (0:ℝ) ≤ (weights i : ℝ) by exact_mod_cast hweights i)
  have hres (j : Fin n) :
      ((goal.coefficient j-c.coefficient j : ℚ) : ℝ)*x j ≤
        (limit : ℝ)*(|goal.coefficient j-c.coefficient j| : ℚ) := by
    calc
      _ ≤ |((goal.coefficient j-c.coefficient j : ℚ) : ℝ)*x j| := le_abs_self _
      _ = |((goal.coefficient j-c.coefficient j : ℚ) : ℝ)| * |x j| := abs_mul _ _
      _ ≤ |((goal.coefficient j-c.coefficient j : ℚ) : ℝ)| * (limit : ℝ) :=
        mul_le_mul_of_nonneg_left (hlimit j) (abs_nonneg _)
      _ = _ := by push_cast; exact mul_comm ..
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun j _ => hres j)
  rw [← Finset.mul_sum] at hsum
  unfold Row.eval at hc ⊢
  have hcast : ((certificateBound rows weights limit goal : ℚ) : ℝ) ≤ (goal.bound : ℝ) := by
    exact_mod_cast hcertificate
  change ((certificateBound rows weights limit goal : ℚ) : ℝ) ≤ _ at hcast
  unfold certificateBound at hcast
  change ((c.bound + limit*(∑ j, |goal.coefficient j-c.coefficient j|) : ℚ) : ℝ) ≤ _ at hcast
  push_cast at hcast hsum
  simp_rw [sub_mul,Finset.sum_sub_distrib] at hsum
  linarith only [hc,hsum,hcast]


end HlawkaSchatten.LinearCertificate
end

section

open scoped BigOperators

namespace HlawkaSchatten.Threshold

set_option autoImplicit false


private theorem logScale_pos : 0<logScale := by decide

private theorem logScale_real_pos : 0<(logScale:ℝ) := by exact_mod_cast logScale_pos


private theorem le_ceilDiv_mul (a b : ℕ) (hb : 0<b) : a≤ceilDiv a b*b := by
  have h₁ := Nat.mod_lt (a+b-1) hb
  have h₂ := Nat.mod_add_div' (a+b-1) b
  unfold ceilDiv
  omega

private theorem floorDiv_real (a b : ℕ) (hb : 0<b) :
    ((a/b:ℕ):ℝ)≤(a:ℝ)/b := by
  rw [le_div_iff₀ (show (0:ℝ)<b by exact_mod_cast hb)]
  exact_mod_cast Nat.div_mul_le_self a b

private theorem ceilDiv_real (a b : ℕ) (hb : 0<b) :
    (a:ℝ)/b≤(ceilDiv a b:ℝ) := by
  rw [div_le_iff₀ (show (0:ℝ)<b by exact_mod_cast hb)]
  exact_mod_cast le_ceilDiv_mul a b hb


private theorem scaledFloor (a b : ℕ) (hb : 0<b) :
    logScaled (a*logScale/b)≤(a:ℝ)/b := by
  calc
    _ ≤ (((a*logScale:ℕ):ℝ)/b)/logScale :=
      div_le_div_of_nonneg_right (floorDiv_real (a*logScale) b hb) logScale_real_pos.le
    _ = _ := by push_cast; field_simp [logScale_real_pos.ne']

private theorem scaledCeil (a b : ℕ) (hb : 0<b) :
    (a:ℝ)/b≤logScaled (ceilDiv (a*logScale) b) := by
  calc
    _ = (((a*logScale:ℕ):ℝ)/b)/logScale := by
      push_cast
      field_simp [logScale_real_pos.ne']
    _ ≤ _ := div_le_div_of_nonneg_right (ceilDiv_real (a*logScale) b hb) logScale_real_pos.le

private theorem scaledFloorMul (a b : ℕ) :
    logScaled (a*b/logScale)≤logScaled a*logScaled b := by
  calc
    _ ≤ (((a*b:ℕ):ℝ)/logScale)/logScale :=
      div_le_div_of_nonneg_right (floorDiv_real (a*b) logScale logScale_pos) logScale_real_pos.le
    _ = _ := by push_cast; ring

private theorem scaledCeilMul (a b : ℕ) :
    logScaled a*logScaled b≤logScaled (ceilDiv (a*b) logScale) := by
  calc
    _ = (((a*b:ℕ):ℝ)/logScale)/logScale := by push_cast; ring
    _ ≤ _ := div_le_div_of_nonneg_right (ceilDiv_real (a*b) logScale logScale_pos) logScale_real_pos.le



private theorem lowerLogPower_sound {a b : ℕ} {r : ℝ} (hr : 0≤r)
    (ha : logScaled a≤r) (hb : logScaled b≤r^2) (j : ℕ) :
    logScaled (lowerLogPower a b j)≤r^(2*j+1) := by
  induction j with
  | zero => simpa [lowerLogPower] using ha
  | succ j ih =>
    rw [lowerLogPower,show 2*(j+1)+1=(2*j+1)+2 by omega,pow_add]
    exact (scaledFloorMul _ _).trans (mul_le_mul ih hb (by positivity) (by positivity))

private theorem upperLogPower_sound {a b : ℕ} {r : ℝ} (hr : 0≤r)
    (ha : r≤logScaled a) (hb : r^2≤logScaled b) (j : ℕ) :
    r^(2*j+1)≤logScaled (upperLogPower a b j) := by
  induction j with
  | zero => simpa [upperLogPower] using ha
  | succ j ih =>
    rw [upperLogPower,show 2*(j+1)+1=(2*j+1)+2 by omega,pow_add]
    exact (mul_le_mul ih hb (by positivity) (by positivity)).trans (scaledCeilMul _ _)

private theorem logTerm_floor (a b : ℕ) (hb : 0<b) :
    logScaled (2*a/b)≤2*logScaled a/b := by
  calc
    _ ≤ (((2*a:ℕ):ℝ)/b)/logScale :=
      div_le_div_of_nonneg_right (floorDiv_real (2*a) b hb) logScale_real_pos.le
    _ = _ := by push_cast; ring

private theorem logTerm_ceil (m a b : ℕ) (hb : 0<b) :
    (m:ℝ)*logScaled a/b≤logScaled (ceilDiv (m*a) b) := by
  calc
    _ = (((m*a:ℕ):ℝ)/b)/logScale := by push_cast; ring
    _ ≤ _ := div_le_div_of_nonneg_right (ceilDiv_real (m*a) b hb) logScale_real_pos.le


private theorem normalizedLogBoundsWithTerms_sound (n a b : ℕ) (hb : 0<b) (hba : b≤a) (hab : a≤2*b) :
    logScaled (normalizedLogBoundsWithTerms n a b).1≤Real.log ((a:ℝ)/b) ∧
      Real.log ((a:ℝ)/b)≤logScaled (normalizedLogBoundsWithTerms n a b).2 := by
  let r := ((a-b:ℕ):ℝ)/((a+b:ℕ):ℝ)
  let lo := (a-b)*logScale/(a+b)
  let hi := ceilDiv ((a-b)*logScale) (a+b)
  let ls := lo*lo/logScale
  let us := ceilDiv (hi*hi) logScale
  have hab_pos : 0<a+b := by omega
  have hr : 0≤r := by dsimp [r]; positivity
  have hA : (a:ℝ)≤2*(b:ℝ) := by exact_mod_cast hab
  have hB : (0:ℝ)<b := by exact_mod_cast hb
  have hA₀ : 0<(a:ℝ) := by exact_mod_cast (hb.trans_le hba)
  have hr₃ : r≤1/3 := by
    dsimp [r]
    rw [Nat.cast_sub hba,Nat.cast_add,div_le_iff₀ (add_pos hA₀ hB)]
    linarith only [hA]
  have hr₁ : r<1 := hr₃.trans_lt (by norm_num)
  have hratio : (1+r)/(1-r)=(a:ℝ)/b := by
    dsimp [r]
    rw [Nat.cast_sub hba,Nat.cast_add]
    field_simp [hB.ne']
    <;> ring
  have hlo : logScaled lo≤r := scaledFloor _ _ hab_pos
  have hhi : r≤logScaled hi := scaledCeil _ _ hab_pos
  have hls : logScaled ls≤r^2 := by
    rw [pow_two]
    exact (scaledFloorMul lo lo).trans (mul_le_mul hlo hlo (by positivity) hr)
  have hus : r^2≤logScaled us := by
    rw [pow_two]
    exact (mul_le_mul hhi hhi hr (by positivity)).trans (scaledCeilMul hi hi)
  have hLo (j : ℕ) : logScaled (2*lowerLogPower lo ls j/(2*j+1))≤
      2*(r^(2*j+1))/((2*j+1:ℕ):ℝ) := by
    exact (logTerm_floor _ _ (by omega)).trans
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (lowerLogPower_sound hr hlo hls j)
        (by norm_num)) (by positivity))
  have hHi (j : ℕ) : 2*(r^(2*j+1))/((2*j+1:ℕ):ℝ)≤
      logScaled (ceilDiv (2*upperLogPower hi us j) (2*j+1)) := by
    refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (upperLogPower_sound hr hhi hus j) (by norm_num)) (by positivity)).trans ?_
    exact logTerm_ceil 2 _ _ (by omega)
  have hmainder : 2*(r^(2*n+1)/(1-r^2))≤logScaled (ceilDiv (9*upperLogPower hi us n) 4) := by
    have hrsq : r^2≤(1/3:ℝ)^2 := by gcongr
    have hn : 0<1-r^2 := by linarith only [hrsq]
    have hp : 0≤r^(2*n+1) := pow_nonneg hr _
    have hf : (2:ℝ)/(1-r^2)≤9/4 := by
      rw [div_le_iff₀ hn]
      linarith only [hrsq]
    have hrat : 2*(r^(2*n+1)/(1-r^2)) ≤ 9*r^(2*n+1)/4 := by
      calc
        _ = (2/(1-r^2))*r^(2*n+1) := by ring
        _ ≤ (9/4)*r^(2*n+1) := mul_le_mul_of_nonneg_right hf hp
        _ = _ := by ring
    refine hrat.trans ((div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (upperLogPower_sound hr hhi hus n) (by norm_num)) (by norm_num)).trans ?_)
    exact logTerm_ceil 9 _ 4 (by decide)
  have C₁ := Real.sum_range_le_log_div hr hr₁ n
  have C₂ := Real.log_div_le_sum_range_add hr hr₁ n
  rw [hratio] at C₁ C₂
  have H₁ := Finset.sum_le_sum (s:=Finset.range n) fun j _ => hLo j
  have H₂ := Finset.sum_le_sum (s:=Finset.range n) fun j _ => hHi j
  simp only [logScaled,← Finset.sum_div,← Nat.cast_sum] at H₁ H₂
  push_cast at H₁ H₂
  have C (j : ℕ) : 2*r^(2*j+1)/(2*(j:ℝ)+1)=2*(r^(2*j+1)/(2*(j:ℝ)+1)) := by ring
  simp_rw [C,← Finset.mul_sum] at H₁ H₂
  constructor
  · change logScaled (∑ j ∈ Finset.range n,2*lowerLogPower lo ls j/(2*j+1))≤_
    simp only [logScaled,Nat.cast_sum]
    linarith only [H₁,C₁]
  · change _≤logScaled ((∑ j ∈ Finset.range n,ceilDiv (2*upperLogPower hi us j) (2*j+1))+
        ceilDiv (9*upperLogPower hi us n) 4)
    simp only [logScaled,Nat.cast_add,add_div,Nat.cast_sum] at hmainder ⊢
    linarith only [H₂,C₂,hmainder]


private theorem normalizedLogBounds_sound (a b : ℕ) (hb : 0<b) (hba : b≤a) (hab : a≤2*b) :
    logScaled (normalizedLogBounds a b).1≤Real.log ((a:ℝ)/b) ∧
      Real.log ((a:ℝ)/b)≤logScaled (normalizedLogBounds a b).2 :=
  normalizedLogBoundsWithTerms_sound 22 a b hb hba hab


end HlawkaSchatten.Threshold
end

section

namespace HlawkaSchatten.Threshold

set_option autoImplicit false






private theorem exact_log_two_bounds : normalizedLogBounds 2 1=logTwoIntegerBounds := by
  decide +kernel


private theorem LogWitness.real_eq {a : LogWitness} {x : ℚ} (ha : a.Valid x) :
    (x:ℝ)=(a.num:ℝ)/a.den*(2:ℝ)^a.shift := by
  rw [ha.2.2.2]
  simp [LogWitness.rational]

private theorem LogWitness.real_pos {a : LogWitness} {x : ℚ} (ha : a.Valid x) : 0<(x:ℝ) := by
  rw [LogWitness.real_eq ha]
  have hn : 0<a.num := ha.1.trans_le ha.2.1
  have hn' : 0<(a.num:ℝ) := by exact_mod_cast hn
  have hd' : 0<(a.den:ℝ) := by exact_mod_cast ha.1
  exact mul_pos (div_pos hn' hd') (zpow_pos (by norm_num) _)

private theorem LogWitness.sound {a : LogWitness} {x : ℚ} (ha : a.Valid x) :
    (a.bounds.1:ℝ)/logScale≤Real.log (x:ℝ) ∧
      Real.log (x:ℝ)≤(a.bounds.2:ℝ)/logScale := by
  have hb := normalizedLogBounds_sound a.num a.den ha.1 ha.2.1 ha.2.2.1
  have ht := normalizedLogBounds_sound 2 1 (by decide) (by decide) (by decide)
  rw [exact_log_two_bounds] at ht
  norm_num at ht
  have hn : (0:ℝ)<a.num := by exact_mod_cast (ha.1.trans_le ha.2.1)
  have hd : (0:ℝ)<a.den := by exact_mod_cast ha.1
  rw [LogWitness.real_eq ha,Real.log_mul (div_pos hn hd).ne' (zpow_pos (by norm_num : (0:ℝ)<2) _).ne',
    Real.log_zpow]
  by_cases h : 0≤a.shift
  · rw [LogWitness.bounds,if_pos h]
    push_cast
    simp only [add_div,mul_div_assoc]
    have hE : (0:ℝ)≤a.shift := by exact_mod_cast h
    exact ⟨add_le_add hb.1 (mul_le_mul_of_nonneg_left ht.1 hE),
      add_le_add hb.2 (mul_le_mul_of_nonneg_left ht.2 hE)⟩
  · rw [LogWitness.bounds,if_neg h]
    push_cast
    simp only [add_div,mul_div_assoc]
    have hE : (a.shift:ℝ)≤0 := by exact_mod_cast (le_of_not_ge h)
    exact ⟨add_le_add hb.1 (mul_le_mul_of_nonpos_left ht.2 hE),
      add_le_add hb.2 (mul_le_mul_of_nonpos_left ht.1 hE)⟩

private theorem scale_pos : (0:ℝ)<logScale := by norm_num [logScale]

private theorem rational_rpow_upper {x y p : ℚ} (a b : LogWitness)
    (ha : a.Valid x) (hb : b.Valid y) (hp : 0≤p)
    (test : (p:ℚ)*(a.bounds.2:ℚ)≤(b.bounds.1:ℚ)) :
    (x:ℝ)^(p:ℝ)≤(y:ℝ) := by
  have hp' : (0:ℝ)≤p := by exact_mod_cast hp
  have htest : (p:ℝ)*(a.bounds.2:ℝ)≤(b.bounds.1:ℝ) := by exact_mod_cast test
  have hs := div_le_div_of_nonneg_right htest scale_pos.le
  rw [mul_div_assoc] at hs
  apply (Real.log_le_log_iff (Real.rpow_pos_of_pos (LogWitness.real_pos ha) _) (LogWitness.real_pos hb)).mp
  rw [Real.log_rpow (LogWitness.real_pos ha)]
  exact ((mul_le_mul_of_nonneg_left (LogWitness.sound ha).2 hp').trans hs).trans (LogWitness.sound hb).1



end HlawkaSchatten.Threshold
end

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

/-- The `p`-norm of zero is zero. -/
@[simp]
private theorem lpNorm_zero {p : ℝ} (hp : 0 < p) : lpNorm p (0 : ι → E) = 0 := by
  simp [lpNorm, hp.ne']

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

/-- Raising the `p`-norm to the `p`-th power recovers the sum of `p`-th powers. -/
private theorem lpNorm_rpow {p : ℝ} (hp : 0 < p) (x : ι → E) :
    lpNorm p x ^ p = ∑ i, ‖x i‖ ^ p := by
  unfold lpNorm
  rw [← Real.rpow_mul (Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (norm_nonneg _) _)]
  rw [one_div_mul_cancel hp.ne', Real.rpow_one]

/-- The `p`-norm vanishes iff the vector is zero. -/
private theorem lpNorm_eq_zero_iff {p : ℝ} (hp : 0 < p) (x : ι → E) :
    lpNorm p x = 0 ↔ x = 0 := by
  constructor
  · intro h
    have hs : (∑ i, ‖x i‖ ^ p) = 0 := by
      rw [← lpNorm_rpow hp x, h, Real.zero_rpow hp.ne']
    have hi := (Finset.sum_eq_zero_iff_of_nonneg
      (fun i (_ : i ∈ Finset.univ) ↦ Real.rpow_nonneg (norm_nonneg (x i)) p)).mp hs
    funext i
    exact norm_eq_zero.mp ((Real.rpow_eq_zero (norm_nonneg (x i)) hp.ne').mp
      (hi i (Finset.mem_univ i)))
  · rintro rfl
    exact lpNorm_zero hp

/-- A nonzero vector has strictly positive `p`-norm. -/
private theorem lpNorm_pos {p : ℝ} (hp : 0 < p) {x : ι → E} (hx : x ≠ 0) :
    0 < lpNorm p x :=
  lt_of_le_of_ne (lpNorm_nonneg p x) (Ne.symm ((lpNorm_eq_zero_iff hp x).not.mpr hx))


/-- The `p`-norm scales homogeneously. -/
private theorem lpNorm_smul [NormedSpace ℝ E] {p : ℝ} (hp : 0 < p)
    (c : ℝ) (x : ι → E) : lpNorm p (c • x) = |c| * lpNorm p x := by
  unfold lpNorm
  simp only [Pi.smul_apply, norm_smul, Real.norm_eq_abs,
    Real.mul_rpow (abs_nonneg c) (norm_nonneg _), ← Finset.mul_sum]
  rw [Real.mul_rpow (Real.rpow_nonneg (abs_nonneg c) _)
    (Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (norm_nonneg (x i)) _),
    ← Real.rpow_mul (abs_nonneg c), mul_one_div_cancel hp.ne', Real.rpow_one]

/-- The coordinate `p`-norm is convex for `p ≥ 1`. -/
private theorem convexOn_lpNorm [NormedSpace ℝ E] {p : ℝ} (hp : 1 ≤ p) :
    ConvexOn ℝ Set.univ (lpNorm p : (ι → E) → ℝ) := by
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ a b ha hb _
  have hp0 := zero_lt_one.trans_le hp
  simpa only [lpNorm_smul hp0, abs_of_nonneg ha, abs_of_nonneg hb, smul_eq_mul]
    using lpNorm_add hp (a • x) (b • y)












end HlawkaSchatten.DiagonalConstruction
namespace HlawkaSchatten.DiagonalRealBundle
private theorem sum3 (f : Fin 3 → ℝ) {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    ∑ l, f l = f i + f j + f k := by
  rw [Fin.sum_univ_three]
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all <;> ring
private theorem lpNorm_eq3 (p : ℝ) (x : Fin 3 → ℝ) {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k)
    (hjk : j ≠ k) : lpNorm p x = (|x i| ^ p + |x j| ^ p + |x k| ^ p) ^ (1/p) := by
  unfold lpNorm
  rw [sum3 (fun l ↦ ‖x l‖ ^ p) hij hik hjk]
  simp [Real.norm_eq_abs]
end HlawkaSchatten.DiagonalRealBundle
namespace HlawkaSchatten.DiagonalRealBundle
end HlawkaSchatten.DiagonalRealBundle

set_option autoImplicit false
namespace HlawkaSchatten.DiagonalCutoff12
open HlawkaSchatten.DiagonalConstruction
open scoped BigOperators

private theorem norm_support {ι : Type*} [Fintype ι] {p q : ℝ}
    (hpq : p.HolderConjugate q) (w x : ι → ℝ)
    (hw : (∑ i, |w i| ^ q) ≤ 1) :
    (∑ i, w i*x i) ≤ lpNorm p x := by
  have h := Real.inner_le_Lp_mul_Lq Finset.univ w x hpq.symm
  have hq : 0 ≤ 1/q := hpq.symm.one_div_nonneg
  have hr := Real.rpow_le_rpow
    (Finset.sum_nonneg fun i _ => Real.rpow_nonneg (abs_nonneg (w i)) q) hw hq
  rw [Real.one_rpow] at hr
  have hn := lpNorm_nonneg p x
  have hm := mul_le_mul_of_nonneg_right hr hn
  simpa only [lpNorm, Real.norm_eq_abs, one_mul] using h.trans hm



private theorem power_ratio_upper {x y : ℝ} (m n : ℕ) (hn : 0 < n)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (h : x^m ≤ y^n) :
    x^((m : ℝ)/(n : ℝ)) ≤ y := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hr := Real.rpow_le_rpow (pow_nonneg hx m) h (one_div_nonneg.mpr hn0.le)
  rw [← Real.rpow_natCast x m, ← Real.rpow_natCast y n,
    ← Real.rpow_mul hx, ← Real.rpow_mul hy,
    mul_one_div_cancel hn0.ne', Real.rpow_one] at hr
  simpa only [div_eq_mul_inv, one_div, one_mul] using hr

private theorem norm_support_interval {p b : ℝ} (hp : 1 < p) (hb : 1 < b)
    (hpb : p ≤ b) (w x : Fin 3 → ℝ)
    (hw1 : ∀ i, |w i| ≤ 1)
    (hw : (∑ i, |w i|^(b/(b-1))) ≤ 1) :
    (∑ i, w i*x i) ≤ lpNorm p x := by
  have hqp : b/(b-1) ≤ p/(p-1) := by
    apply (div_le_div_iff₀ (by linarith) (by linarith)).mpr
    nlinarith
  have hq0 : 0 ≤ b/(b-1) := div_nonneg (by linarith) (by linarith)
  apply norm_support (q := p/(p-1))
    ((Real.holderConjugate_iff_eq_conjExponent hp).mpr rfl)
  apply le_trans _ hw
  exact Finset.sum_le_sum fun i _ => Real.rpow_le_rpow_of_exponent_ge'
    (abs_nonneg _) (hw1 i) hq0 hqp

private theorem norm_support_interval_cert {p b : ℝ} (m n : ℕ) (hn : 0 < n)
    (hp : 1 < p) (hb : 1 < b) (hpb : p ≤ b)
    (hconj : b/(b-1) = (m : ℝ)/(n : ℝ))
    (w v x : Fin 3 → ℝ) (hw1 : ∀ i, |w i| ≤ 1) (hv : ∀ i, 0 ≤ v i)
    (hpowers : ∀ i, |w i|^m ≤ (v i)^n) (hs : (∑ i, v i) ≤ 1) :
    (∑ i, w i*x i) ≤ lpNorm p x := by
  apply norm_support_interval hp hb hpb w x hw1
  rw [hconj]
  exact (Finset.sum_le_sum fun i _ =>
    power_ratio_upper m n hn (abs_nonneg _) (hv i) (hpowers i)).trans hs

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

private theorem raw_linear_data_bounds {k A T : ℝ} {X : Fin 3 → Fin 3 → ℝ} {N P : Fin 3 → ℝ}
    (h : RawLinearData k A X N P T) (hA : A ≤ 3) :
    (∀ j i, -3 ≤ X j i ∧ X j i ≤ 3) ∧
    (∀ j, -3 ≤ N j ∧ N j ≤ 3) ∧ (∀ i, -3 ≤ P i ∧ P i ≤ 3) ∧ (-3 ≤ T ∧ T ≤ 3) := by
  have hN (j : Fin 3) : 0 ≤ N j ∧ N j ≤ 3 := by
    refine ⟨h.Nnonneg j,?_⟩
    exact ((h.Ntotal j).trans h.Tcap).trans hA
  refine ⟨?_,?_,?_,?_⟩
  · intro j i;have hc := h.coord j i;have hn := hN j;constructor <;> linarith
  · intro j;have hn := hN j;constructor <;> linarith
  · intro i;have hn := hN i;have ht := h.Ptriangle i
    have hz := h.Pnonneg i;constructor <;> linarith
  · constructor <;> linarith only [h.Tone,h.Tcap,hA]



private theorem abs_signValue (b : Bool) : |signValue b|=1 := by
  cases b <;> norm_num [signValue]

private theorem abs_signedPair (X : Fin 3 → Fin 3 → ℝ) (signs : Fin 3 → Fin 3 → Bool) (i h : Fin 3) :
    |signedPair X signs i h|=|pair X i h| := by
  simp [signedPair,abs_mul,abs_signValue]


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
private theorem norm_cap_of_power_budget {p a U : ℝ} (hp : 0 < p) (ha : 0 ≤ a)
    (hap : a ≤ p) (hU : 0 ≤ U) (b x : Fin 3 → ℝ)
    (hb0 : ∀ i, 0 ≤ b i) (hb1 : ∀ i, b i ≤ 1)
    (hx : ∀ i, |x i| ≤ U*b i) (hbudget : (∑ i, (b i)^a) ≤ 1) :
    lpNorm p x ≤ U := by
  have hs : (∑ i, (b i)^p) ≤ 1 :=
    (Finset.sum_le_sum fun i _ => Real.rpow_le_rpow_of_exponent_ge'
      (hb0 i) (hb1 i) ha hap).trans hbudget
  have hsum : (∑ i, ‖x i‖^p) ≤ U^p := by
    calc
      _ ≤ ∑ i, U^p*(b i)^p := by
        apply Finset.sum_le_sum
        intro i _
        rw [Real.norm_eq_abs, ← Real.mul_rpow hU (hb0 i)]
        exact Real.rpow_le_rpow (abs_nonneg _) (hx i) hp.le
      _ = U^p*(∑ i, (b i)^p) := by rw [Finset.mul_sum]
      _ ≤ U^p*1 := mul_le_mul_of_nonneg_left hs (Real.rpow_nonneg hU p)
      _ = U^p := mul_one _
  have h := Real.rpow_le_rpow
    (Finset.sum_nonneg fun i _ => Real.rpow_nonneg (norm_nonneg (x i)) p)
    hsum (one_div_nonneg.mpr hp.le)
  rw [one_div, Real.rpow_rpow_inv hU hp.ne'] at h
  simpa only [lpNorm, one_div] using h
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


private theorem lpNorm_antitone_exponent_three {p q : ℝ} (hp : 1 ≤ p) (hpq : p ≤ q)
    (X : Fin 3 → ℝ) : lpNorm q X ≤ lpNorm p X := by
  by_cases hX : X = 0
  · simp [hX,lpNorm_zero (show 0 < p by linarith),lpNorm_zero (show 0 < q by linarith)]
  have hp₀ : 0 < p := by linarith
  have hN := lpNorm_pos hp₀ hX
  apply HlawkaSchatten.DiagonalCutoff12.norm_cap_of_power_budget (a := p)
    (hp₀.trans_le hpq) hp₀.le hpq hN.le (fun i => |X i| / lpNorm p X) X
  · intro i; positivity
  · intro i; apply (div_le_one hN).mpr
    simpa only [Real.norm_eq_abs] using norm_apply_le_lpNorm hp X i
  · intro i; rw [mul_div_cancel₀ _ hN.ne']
  · simp_rw [Real.div_rpow (abs_nonneg _) hN.le, ← Finset.sum_div]
    rw [lpNorm_rpow hp₀]
    simp only [Real.norm_eq_abs]
    have hm : (∑ i : Fin 3, |X i| ^ p) ≠ 0 := by
      rw [← show lpNorm p X ^ p = ∑ i : Fin 3, |X i| ^ p by simpa [Real.norm_eq_abs] using lpNorm_rpow hp₀ X]
      positivity
    rw [div_self hm]

private theorem signed_chart_pair_norm {p k A d : ℝ} {X : Matrix3}
    {orders : Fin 3 → Fin 3 → Fin 3} {signs : Fin 3 → Fin 3 → Bool}
    (h : OrderedChart p k A d X orders signs) (j : Fin 3) :
    lpNorm p ![signedPair X signs j (orders j 0),signedPair X signs j (orders j 1),
      signedPair X signs j (orders j 2)] = lpNorm p (pair X j) := by
  let A0 := signedPair X signs j (orders j 0)
  let A1 := signedPair X signs j (orders j 1)
  let A2 := signedPair X signs j (orders j 2)
  change lpNorm p ![A0,A1,A2] = _
  have h01 : orders j 0 ≠ orders j 1 := fun e => (by decide : (0:Fin 3) ≠ 1) ((h.permutation j).1 e)
  have h02 : orders j 0 ≠ orders j 2 := fun e => (by decide : (0:Fin 3) ≠ 2) ((h.permutation j).1 e)
  have h12 : orders j 1 ≠ orders j 2 := fun e => (by decide : (1:Fin 3) ≠ 2) ((h.permutation j).1 e)
  rw [lpNorm_eq3 p (pair X j) h01 h02 h12]
  simp [lpNorm,Fin.sum_univ_three,Real.norm_eq_abs,A0,A1,A2,abs_signedPair]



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

@[simp] private theorem dot_neg (a : FrameForm) (z : Fin 16 → ℝ) : dotForm (-a) z= -dotForm a z := by
  simp only [dotForm,Pi.neg_apply,Rat.cast_neg,neg_mul,Finset.sum_neg_distrib]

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

@[simp] private theorem dot_totalNorm (p : ℝ) (X : Matrix3) :
    dotForm totalNormForm (chartPoint p X)=lpNorm p (total X) := by
  rw [totalNormForm,dot_unit]; rfl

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




private theorem chartPoint_bounded {p k A : ℝ} (hp : 1≤p) {X : Matrix3} (hX : RawFrame p k A X)
    (hA : A≤3) (i : Fin 16) : |chartPoint p X i|≤(3:ℝ) := by
  have H := raw_linear_data_bounds (raw_linear_data hp X hX) hA
  apply abs_le.mpr
  fin_cases i
  · exact H.1 0 0
  · exact H.1 0 1
  · exact H.1 0 2
  · exact H.1 1 0
  · exact H.1 1 1
  · exact H.1 1 2
  · exact H.1 2 0
  · exact H.1 2 1
  · exact H.1 2 2
  · exact H.2.1 0
  · exact H.2.1 1
  · exact H.2.1 2
  · exact H.2.2.1 0
  · exact H.2.2.1 1
  · exact H.2.2.1 2
  · exact H.2.2.2


end HlawkaSchatten.MiddlePrimal
end

section

open scoped BigOperators
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4
open HlawkaSchatten.DiagonalCutoff6 HlawkaSchatten.LinearCertificate

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false





private theorem cyclicOther_distinct (i : Fin 3) (b : Bool) :
    i≠cyclicOther i b ∧ i≠cyclicOther i (!b) ∧ cyclicOther i b≠cyclicOther i (!b) := by
  revert i b
  decide




private theorem BaseRule.sound {θ : ChartParameters} {p : ℝ} {X : Matrix3}
    {o : Fin 3 → Fin 3 → Fin 3} {s : Fin 3 → Fin 3 → Bool}
    (h : ChartFacts θ p X o s) (r : BaseRule) : (r.row θ o s).eval (chartPoint p X)≤(r.row θ o s).bound := by
  have f := raw_linear_data h.pOne X h.chart.raw
  have hA : (θ.A:ℝ)≤3 := by exact_mod_cast h.ALimit
  have hAbs := chartPoint_bounded h.pOne h.chart.raw hA
  cases r <;> simp only [BaseRule.row,asRow_eval,asRow_bound,dot_unit,dot_add,dot_sub,dot_neg,
    dot_mul_const,dot_row,dot_pairNorm,dot_totalNorm,dot_coord,dot_total,dot_signedPair,
    Rat.cast_ofNat,Rat.cast_one,Rat.cast_neg,Rat.cast_zero]
  · exact f.Tcap
  · linarith only [f.Tone]
  · rename_i j b
    cases b <;> simp only [signedForm,if_false,if_true,Bool.false_eq_true,dot_neg,dot_unit]
    · exact (neg_le_abs _).trans (hAbs j)
    · exact (le_abs_self _).trans (hAbs j)
  · rename_i i; linarith only [f.Ntotal i]
  · rename_i i; linarith only [f.Ptriangle i]
  · rename_i i; linarith only [f.Ptotal i]
  · rename_i i; linarith only [f.Tpair i]
  · rename_i i b
    obtain ⟨h₁,h₂,h₃⟩ := cyclicOther_distinct i b
    linarith only [f.reverse _ _ _ h₁ h₂ h₃]
  · rename_i i; linarith only [f.Pnonneg i]
  · rename_i i; linarith only [f.Nnonneg i]
  · rename_i i j b
    cases b <;> simp only [signedForm,if_false,if_true,Bool.false_eq_true,dot_neg,dot_coord]
    · linarith only [(f.coord i j).1]
    · linarith only [(f.coord i j).2]
  · rename_i j b
    have H : -lpNorm p (total X)≤total X j ∧ total X j≤lpNorm p (total X) := by
      simpa only [total_eq,Pi.add_apply] using f.column j
    cases b <;> simp only [signedForm,if_false,if_true,Bool.false_eq_true,dot_neg,dot_total]
    · linarith only [H.1]
    · linarith only [H.2]
  · rename_i i; linarith only [(h.chart.ordered i).1]
  · rename_i i; linarith only [(h.chart.ordered i).2.1]
  · rename_i i; linarith only [(h.chart.ordered i).2.2]
  · rename_i i
    have N : |signedPair X s i (o i 0)|≤lpNorm p (pair X i) := by
      rw [abs_signedPair]
      simpa only [Real.norm_eq_abs] using norm_apply_le_lpNorm h.pOne (pair X i) (o i 0)
    exact sub_nonpos.mpr ((le_abs_self _).trans N)
  · rename_i i; exact sub_nonpos.mpr (h.chart.main i)
  · rename_i i; linarith only [h.fullCap i]
  · rename_i b
    cases b <;> simp only [signedForm,if_false,if_true,Bool.false_eq_true,dot_neg,sumRowForm,
      dot_add,dot_row,Rat.cast_ofNat,Rat.cast_neg]
    · linarith only [f.sum]
    · linarith only [f.sum]


private theorem objectiveRow_absurd {θ : ChartParameters} {p : ℝ} {X : Matrix3}
    {o : Fin 3 → Fin 3 → Fin 3} {s : Fin 3 → Fin 3 → Bool} (h : ChartFacts θ p X o s)
    (L : ℚ) (hl : L<6*θ.k-3)
    (goal : (objectiveRow θ.k L).eval (chartPoint p X)≤(objectiveRow θ.k L).bound) : False := by
  have hL : (L:ℝ)<6*(θ.k:ℝ)-3 := by exact_mod_cast hl
  have f := (raw_linear_data h.pOne X h.chart.raw).failure
  simp only [objectiveRow,asRow_eval,asRow_bound,dot_sub,dot_mul_const,dot_add,dot_pairNorm,dot_totalNorm] at goal
  linarith only [goal,f,hL]


end HlawkaSchatten.MiddlePrimal
end

section

open scoped BigOperators
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4
open HlawkaSchatten.DiagonalCutoff6 HlawkaSchatten.LinearCertificate HlawkaSchatten.Threshold

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false








private theorem RatioRanges.covers_bisection (R : RatioRanges) {X : Matrix3}
    {o : Fin 3 → Fin 3 → Fin 3} {s : Fin 3 → Fin 3 → Bool}
    (h : R.Contains X o s) (i : Fin 3) (small : Bool) :
    (R.bisect i small false).Contains X o s ∨ (R.bisect i small true).Contains X o s := by
  rcases h i with ⟨h₀,h₁,h₂,h₃⟩
  cases small
  · by_cases H : signedPair X s i (o i 1)≤↑(((R i).loM+(R i).hiM)/2)*signedPair X s i (o i 0)
    · left; intro k
      by_cases e : k=i
      · subst k; simpa [RatioRanges.bisect,RatioBounds.cut] using And.intro h₀ (And.intro H (And.intro h₂ h₃))
      · simpa [RatioRanges.bisect,Function.update_of_ne e] using h k
    · right; intro k
      by_cases e : k=i
      · subst k; simpa [RatioRanges.bisect,RatioBounds.cut] using
          And.intro (lt_of_not_ge H).le (And.intro h₁ (And.intro h₂ h₃))
      · simpa [RatioRanges.bisect,Function.update_of_ne e] using h k
  · by_cases H : signedPair X s i (o i 2)≤↑(((R i).loS+(R i).hiS)/2)*signedPair X s i (o i 0)
    · left; intro k
      by_cases e : k=i
      · subst k; simpa [RatioRanges.bisect,RatioBounds.cut] using And.intro h₀ (And.intro h₁ (And.intro h₂ H))
      · simpa [RatioRanges.bisect,Function.update_of_ne e] using h k
    · right; intro k
      by_cases e : k=i
      · subst k; simpa [RatioRanges.bisect,RatioBounds.cut] using
          And.intro h₀ (And.intro h₁ (And.intro (lt_of_not_ge H).le h₃))
      · simpa [RatioRanges.bisect,Function.update_of_ne e] using h k



private theorem ratioRow_sound {o : Fin 3 → Fin 3 → Fin 3} {s : Fin 3 → Fin 3 → Bool} {R : RatioRanges}
    {X : Matrix3} (hj : R.Contains X o s) (p : ℝ) (i : Fin 3) (small upper : Bool) :
    (ratioRow o s R i small upper).eval (chartPoint p X)≤(ratioRow o s R i small upper).bound := by
  obtain ⟨h₀,h₁,h₂,h₃⟩ := hj i
  cases small <;> cases upper <;> simp only [ratioRow,Bool.false_eq_true,if_false,if_true,asRow_eval,
    asRow_bound,dot_sub,dot_mul_const,dot_signedPair,Rat.cast_zero] <;> linarith only [h₀,h₁,h₂,h₃]


private theorem capRow_sound (cap : AffineCap) {o : Fin 3 → Fin 3 → Fin 3} {s : Fin 3 → Fin 3 → Bool}
    {X : Matrix3} {p : ℝ} (i : Fin 3) (bound : lpNorm p (pair X i) ≤
      (cap.constant:ℝ)*signedPair X s i (o i 0)+(cap.middle:ℝ)*signedPair X s i (o i 1)+
        (cap.small:ℝ)*signedPair X s i (o i 2)) :
    (capRow cap o s i).eval (chartPoint p X)≤(capRow cap o s i).bound := by
  simp only [capRow,asRow_eval,asRow_bound,dot_sub,dot_mul_const,dot_pairNorm,dot_signedPair,Rat.cast_zero]
  linarith only [bound]




end HlawkaSchatten.MiddlePrimal
end

section

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4
open HlawkaSchatten.DiagonalCutoff6 HlawkaSchatten.LinearCertificate

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option maxHeartbeats 1000000

private theorem affine_norm_segment {a l u x α β γ δ c b b' : ℝ} (ha : 1≤a)
    (hL : l≤x) (hU : x≤u)
    (hl : lpNorm a ![1,α*l+β,γ*l+δ]≤c+b*(α*l+β)+b'*(γ*l+δ))
    (hu : lpNorm a ![1,α*u+β,γ*u+δ]≤c+b*(α*u+β)+b'*(γ*u+δ)) :
    lpNorm a ![1,α*x+β,γ*x+δ]≤c+b*(α*x+β)+b'*(γ*x+δ) := by
  rcases eq_or_lt_of_le (hL.trans hU) with h | h
  · have hx : x=l := le_antisymm (by simpa only [←h] using hU) hL
    simpa only [hx] using hl
  let t := (x-l)/(u-l)
  have ht₀ : 0≤t := div_nonneg (sub_nonneg.mpr hL) (sub_nonneg.mpr h.le)
  have ht₁ : t≤1 := (div_le_one (sub_pos.mpr h)).mpr (sub_le_sub_right hU _)
  have hx : (1-t)*l+t*u=x := by
    dsimp [t]
    field_simp [sub_ne_zero.mpr h.ne']
    ring
  have eqV : (1-t) • ![1,α*l+β,γ*l+δ]+t • ![1,α*u+β,γ*u+δ]=
      ![1,α*x+β,γ*x+δ] := by
    ext i
    fin_cases i <;> simp [Pi.smul_apply,Pi.add_apply,smul_eq_mul] <;>
      first | (rw [←hx]; ring) | ring
  have H := (convexOn_lpNorm (ι := Fin 3) (E := ℝ) ha).2 (Set.mem_univ ![1,α*l+β,γ*l+δ])
    (Set.mem_univ ![1,α*u+β,γ*u+δ]) (sub_nonneg.mpr ht₁) ht₀ (by ring : 1-t+t=1)
  rw [eqV] at H
  calc
    _ ≤ _ := H
    _ ≤ (1-t)*(c+b*(α*l+β)+b'*(γ*l+δ))+t*(c+b*(α*u+β)+b'*(γ*u+δ)) :=
      add_le_add (mul_le_mul_of_nonneg_left hl (sub_nonneg.mpr ht₁)) (mul_le_mul_of_nonneg_left hu ht₀)
    _ = _ := by rw [←hx]; ring


/-- A norm cap on a rectangle intersected with the ordered half-plane `y ≤ x`. -/
private theorem lpNorm_affine_clipped_rectangle {p a l u l' u' c b b' x y : ℝ}
    (ha : 1≤a) (hap : a≤p)
    (hLower : BelowPairCap a c b b' (max l l') l' ∧ BelowPairCap a c b b' u l')
    (hDiagonal : max l l'≤min u u' →
      BelowPairCap a c b b' (max l l') (max l l') ∧ BelowPairCap a c b b' (min u u') (min u u'))
    (hUpper : max l u'≤u → BelowPairCap a c b b' (max l u') u' ∧ BelowPairCap a c b b' u u')
    (hxL : l≤x) (hxU : x≤u) (hyL : l'≤y) (hyU : y≤u') (ho : y≤x) :
    lpNorm p ![1,x,y]≤c+b*x+b'*y := by
  apply (lpNorm_antitone_exponent_three ha hap _).trans
  have hx : max l l'≤x := max_le hxL (hyL.trans ho)
  have lower : BelowPairCap a c b b' x l' := by
    simpa only [BelowPairCap,one_mul,add_zero,zero_mul,zero_add] using
      affine_norm_segment (α:=1) (β:=0) (γ:=0) (δ:=l') ha hx hxU
        (by simpa [BelowPairCap] using hLower.1) (by simpa [BelowPairCap] using hLower.2)
  have upper : BelowPairCap a c b b' x (min x u') := by
    rcases le_total x u' with h | h
    · rw [min_eq_left h]
      have hx' := le_min hxU h
      have H := hDiagonal (hx.trans hx')
      simpa only [BelowPairCap,one_mul,add_zero] using
        affine_norm_segment (α:=1) (β:=0) (γ:=1) (δ:=0) ha hx hx'
          (by simpa [BelowPairCap] using H.1) (by simpa [BelowPairCap] using H.2)
    · rw [min_eq_right h]
      have hx' := max_le hxL h
      have H := hUpper (hx'.trans hxU)
      simpa only [BelowPairCap,one_mul,add_zero,zero_mul,zero_add] using
        affine_norm_segment (α:=1) (β:=0) (γ:=0) (δ:=u') ha hx' hxU
          (by simpa [BelowPairCap] using H.1) (by simpa [BelowPairCap] using H.2)
  simpa only [one_mul,add_zero,zero_mul,zero_add] using
    affine_norm_segment (α:=0) (β:=x) (γ:=1) (δ:=0) ha hyL (le_min ho hyU)
      (by simpa [BelowPairCap] using lower) (by simpa [BelowPairCap] using upper)

/-- The clipped-box cap rescales from pair-coordinate ratios to a physical chart row. -/
private theorem chart_clipped_rectangle_cap {p k A d a l u l' u' c b b' : ℝ}
    (ha : 1≤a) (hap : a≤p)
    (hLower : BelowPairCap a c b b' (max l l') l' ∧ BelowPairCap a c b b' u l')
    (hDiagonal : max l l'≤min u u' →
      BelowPairCap a c b b' (max l l') (max l l') ∧ BelowPairCap a c b b' (min u u') (min u u'))
    (hUpper : max l u'≤u → BelowPairCap a c b b' (max l u') u' ∧ BelowPairCap a c b b' u u')
    {X : Matrix3} {o : Fin 3 → Fin 3 → Fin 3} {s : Fin 3 → Fin 3 → Bool}
    (hx : OrderedChart p k A d X o s) (i : Fin 3) (hm : 0<signedPair X s i (o i 0))
    (hZ : l*signedPair X s i (o i 0)≤signedPair X s i (o i 1))
    (hZZ : signedPair X s i (o i 1)≤u*signedPair X s i (o i 0))
    (hW : l'*signedPair X s i (o i 0)≤signedPair X s i (o i 2))
    (hWW : signedPair X s i (o i 2)≤u'*signedPair X s i (o i 0)) :
    lpNorm p (pair X i)≤c*signedPair X s i (o i 0)+b*signedPair X s i (o i 1)+
      b'*signedPair X s i (o i 2) := by
  let M := signedPair X s i (o i 0)
  let U := signedPair X s i (o i 1)
  let V := signedPair X s i (o i 2)
  have hM : 0<M := hm
  have ho : V/M≤U/M := div_le_div_of_nonneg_right (hx.ordered i).2.1 hM.le
  have h := lpNorm_affine_clipped_rectangle ha hap hLower hDiagonal hUpper
    ((le_div_iff₀ hM).mpr hZ) ((div_le_iff₀ hM).mpr hZZ)
    ((le_div_iff₀ hM).mpr hW) ((div_le_iff₀ hM).mpr hWW) ho
  have hs : M • ![1,U/M,V/M] = ![M,U,V] := by
    ext j
    fin_cases j <;> simp [Pi.smul_apply, mul_div_cancel₀, hM.ne']
  change lpNorm p (pair X i)≤c*M+b*U+b'*V
  rw [← signed_chart_pair_norm hx i]
  change lpNorm p ![M,U,V]≤c*M+b*U+b'*V
  rw [← hs,lpNorm_smul (by linarith only [ha,hap] : 0<p),abs_of_pos hM]
  calc
    _ ≤ M*(c+b*(U/M)+b'*(V/M)) := mul_le_mul_of_nonneg_left h hM.le
    _ = _ := by field_simp [hM.ne'] <;> ring


end HlawkaSchatten.MiddlePrimal
end

section

open scoped BigOperators
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6 HlawkaSchatten.Threshold

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false



private theorem upperPowerCheck_sound {x a y : ℚ} (H : upperPowerCheck x a y) (ha : 0<a) :
    (x:ℝ)^(a:ℝ)≤(y:ℝ) := by
  by_cases hx : x=0
  · subst x
    have hA : (0:ℝ)<a := by exact_mod_cast ha
    have h : 0≤y := by simpa only [upperPowerCheck,if_true] using H
    rw [Rat.cast_zero,Real.zero_rpow hA.ne']
    exact_mod_cast h
  · unfold upperPowerCheck at H
    rw [if_neg hx] at H
    exact rational_rpow_upper (logWitnessFor x) (logWitnessFor y) H.1 H.2.1 ha.le H.2.2



private theorem lowerPowerCheck_sound {x a y : ℚ} (H : lowerPowerCheck x a y) (ha : 0<a) :
    (y:ℝ)≤(x:ℝ)^(a:ℝ) :=
  rational_rpow_lower (logWitnessFor x) (logWitnessFor y) H.1 H.2.1 ha.le H.2.2




private theorem VertexPowerData.sound {c : VertexPowerData} {p x y r : ℚ} (H : c.Valid p x y r) :
    lpNorm (p:ℝ) ![1,(x:ℝ),(y:ℝ)]≤(r:ℝ) := by
  have hp : (0:ℝ)<p := by exact_mod_cast H.1
  have hx : (0:ℝ)≤x := by exact_mod_cast H.2.1
  have hy : (0:ℝ)≤y := by exact_mod_cast H.2.2.1
  have hr : (0:ℝ)<r := by exact_mod_cast H.2.2.2.1
  have hX := upperPowerCheck_sound H.2.2.2.2.1 H.1
  have hY := upperPowerCheck_sound H.2.2.2.2.2.1 H.1
  have hR := lowerPowerCheck_sound H.2.2.2.2.2.2 H.1
  have hS : (1:ℝ)+(x:ℝ)^(p:ℝ)+(y:ℝ)^(p:ℝ)≤(r:ℝ)^(p:ℝ) := by
    push_cast at hR
    linarith only [hX,hY,hR]
  have hB := Real.rpow_le_rpow (by positivity : 0≤(1:ℝ)+(x:ℝ)^(p:ℝ)+(y:ℝ)^(p:ℝ))
    hS (one_div_nonneg.mpr hp.le)
  rw [one_div,Real.rpow_rpow_inv hr.le hp.ne'] at hB
  unfold lpNorm
  simp only [Fin.sum_univ_three,Real.norm_eq_abs]
  change (|(1:ℝ)|^(p:ℝ)+|(x:ℝ)|^(p:ℝ)+|(y:ℝ)|^(p:ℝ))^(1/(p:ℝ)) ≤ (r:ℝ)
  rw [abs_one,Real.one_rpow,abs_of_nonneg hx,abs_of_nonneg hy,one_div]
  exact hB






end HlawkaSchatten.MiddlePrimal
end

section

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6
open HlawkaSchatten.LinearCertificate HlawkaSchatten.Threshold

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 5500000



private theorem ClippedCapPowers.at_vertex {v : VertexPowerData} {C : RectangleCap} {a x y : ℚ}
    (h : v.Valid a x y (C.value x y)) :
    BelowPairCap a C.affine.constant C.affine.middle C.affine.small x y := by
  have hv := VertexPowerData.sound h
  unfold RectangleCap.value at hv
  push_cast at hv
  exact hv

private theorem clipped_cap_row_sound {data : Fin 6 → VertexPowerData} {C : RectangleCap} {a : ℚ}
    {p k A d : ℝ} {X : Matrix3} {o : Fin 3 → Fin 3 → Fin 3} {s : Fin 3 → Fin 3 → Bool}
    {R : RatioRanges} (hData : ClippedCapPowers.Valid data C a) (ha : (1:ℝ)≤a) (hap : (a:ℝ)≤p)
    (hX : OrderedChart p k A d X o s) (hR : R.Contains X o s) (i : Fin 3)
    (hDomain : R i=C.domain) (hm : 0<signedPair X s i (o i 0)) :
    (capRow C.affine o s i).eval (chartPoint p X)≤(capRow C.affine o s i).bound := by
  have qi := hR i
  rw [hDomain] at qi
  have hLower := And.intro (ClippedCapPowers.at_vertex hData.1) (ClippedCapPowers.at_vertex hData.2.1)
  have hDiag (h : max C.domain.loM C.domain.loS≤min C.domain.hiM C.domain.hiS) :=
    And.intro (ClippedCapPowers.at_vertex (hData.2.2.1 h).1) (ClippedCapPowers.at_vertex (hData.2.2.1 h).2)
  have hUpper (h : max C.domain.loM C.domain.hiS≤C.domain.hiM) :=
    And.intro (ClippedCapPowers.at_vertex (hData.2.2.2 h).1) (ClippedCapPowers.at_vertex (hData.2.2.2 h).2)
  exact capRow_sound C.affine i (chart_clipped_rectangle_cap ha hap
    (by simpa only [Rat.cast_max] using hLower)
    (fun h => by simpa only [Rat.cast_max,Rat.cast_min] using hDiag (by exact_mod_cast h))
    (fun h => by simpa only [Rat.cast_max] using hUpper (by exact_mod_cast h))
    hX i hm qi.1 qi.2.1 qi.2.2.1 qi.2.2.2)





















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

open HlawkaSchatten.LinearCertificate

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false

private def clippedListBound {m : ℕ} (rows : Fin m → Row 16) (weights : Fin m → ℚ)
    (goal : Row 16) : ℚ :=
  (List.ofFn fun i => weights i * (rows i).bound).sum +
    3 * (List.ofFn fun j =>
      |goal.coefficient j - (List.ofFn fun i => weights i * (rows i).coefficient j).sum|).sum

private theorem clippedListBound_eq {m : ℕ} (rows : Fin m → Row 16)
    (weights : Fin m → ℚ) (goal : Row 16) :
    clippedListBound rows weights goal = certificateBound rows weights 3 goal := by
  simp only [clippedListBound, certificateBound, combined, List.sum_ofFn]

private def ClippedReplayLeaf.checkList {n ns nc nb : ℕ} (M : ClippedChartReplay n ns nc nb)
    (R : RatioRanges) (leaf : ClippedReplayLeaf ns nc nb) : Bool :=
  (if leaf.objective then decide (3 - 6 * M.core.parameters.k < leaf.lower)
    else decide (0 < leaf.lower)) &&
  (List.finRange leaf.count).all (fun j =>
    decide ((leaf.rules j).Valid M R) && decide (0 ≤ leaf.multipliers j)) &&
  decide (clippedListBound (fun j => (leaf.rules j).row M R) leaf.multipliers (leaf.goal M)
    ≤ (leaf.goal M).bound)

private theorem ClippedReplayLeaf.valid_of_checkList {n ns nc nb : ℕ}
    {M : ClippedChartReplay n ns nc nb} {R : RatioRanges} (leaf : ClippedReplayLeaf ns nc nb)
    (h : leaf.checkList M R = true) : leaf.Valid M R := by
  simp only [ClippedReplayLeaf.checkList, Bool.and_eq_true] at h
  refine ⟨?_, ?_, ?_⟩
  · by_cases ho : leaf.objective = true
    · simp only [ho, if_true] at h ⊢
      exact of_decide_eq_true h.1.1
    · simp only [ho, Bool.false_eq_true, if_false] at h ⊢
      exact of_decide_eq_true h.1.1
  · intro j
    have hj := List.all_eq_true.mp h.1.2 j (by simp)
    exact ⟨of_decide_eq_true (Bool.and_eq_true_iff.mp hj).1,
      of_decide_eq_true (Bool.and_eq_true_iff.mp hj).2⟩
  · rw [← clippedListBound_eq]
    exact of_decide_eq_true h.2

private def ClippedChartTree.checkList {n ns nc nb : ℕ} (M : ClippedChartReplay n ns nc nb)
    (R : RatioRanges) : ClippedChartTree ns nc nb → Bool
  | .split i s l r => l.checkList M (R.bisect i s false) && r.checkList M (R.bisect i s true)
  | .order i => decide ((R i).hiM < (R i).loS)
  | .leaf c => c.checkList M R

private theorem ClippedChartTree.check_of_checkList {n ns nc nb : ℕ}
    {M : ClippedChartReplay n ns nc nb} {R : RatioRanges} (tree : ClippedChartTree ns nc nb)
    (h : tree.checkList M R = true) : tree.check M R = true := by
  induction tree generalizing R with
  | split i s l r left right =>
    have checked := Bool.and_eq_true_iff.mp h
    exact Bool.and_eq_true_iff.mpr ⟨left checked.1, right checked.2⟩
  | order i => exact h
  | leaf c => exact decide_eq_true (c.valid_of_checkList h)


end HlawkaSchatten.MiddlePrimal
end

section

open scoped BigOperators
open HlawkaSchatten.DiagonalConstruction

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false

private theorem abs_int_cast (c : ℤ) : |(c : ℝ)| = (c.natAbs : ℝ) := by
  by_cases h : 0 ≤ c
  · rw [abs_of_nonneg (by exact_mod_cast h)]
    simpa only [Int.cast_natCast] using
      congrArg (fun t : ℤ => (t : ℝ)) (Int.natAbs_of_nonneg h).symm
  · have hn : 0 ≤ -c := by omega
    rw [abs_of_neg (by exact_mod_cast lt_of_not_ge h), ← Int.natAbs_neg c]
    simpa only [Int.cast_natCast, Int.cast_neg] using
      congrArg (fun t : ℤ => (t : ℝ)) (Int.natAbs_of_nonneg hn).symm

private theorem integer_support_interval {p b : ℝ} {m n D : ℕ} (hD : 0 < D) (hn : 0 < n)
    (hp : 1 < p) (hb : 1 < b) (hpb : p ≤ b)
    (hconj : b / (b - 1) = (m : ℝ) / n) (c : Fin 3 → ℤ) (u : Fin 3 → ℕ)
    (hbox : ∀ i, (c i).natAbs ≤ D)
    (hpowers : ∀ i, (c i).natAbs ^ m * D ^ n ≤ (u i) ^ n * D ^ m)
    (hs : u 0 + u 1 + u 2 ≤ D) (x : Fin 3 → ℝ) :
    (∑ i, ((c i : ℝ) / D) * x i) ≤ lpNorm p x := by
  have d : 0 < (D : ℝ) := by exact_mod_cast hD
  have absEq (i : Fin 3) : |(c i : ℝ) / D| = ((c i).natAbs : ℝ) / D := by
    rw [abs_div, abs_int_cast, abs_of_nonneg d.le]
  apply HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert m n hn hp hb hpb hconj
    (fun i => (c i : ℝ) / D) (fun i => (u i : ℝ) / D) x
  · intro i
    rw [absEq]
    exact (div_le_one d).mpr (by exact_mod_cast hbox i)
  · intro i
    positivity
  · intro i
    rw [absEq, div_pow, div_pow]
    apply (div_le_div_iff₀ (pow_pos d _) (pow_pos d _)).mpr
    exact_mod_cast hpowers i
  · rw [← Finset.sum_div, Fin.sum_univ_three]
    exact (div_le_one d).mpr (by exact_mod_cast hs)


end HlawkaSchatten.MiddlePrimal
end

section

open scoped BigOperators
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6
open HlawkaSchatten.LinearCertificate

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false

private theorem lpSupportRow_of_norm_support {n : ℕ} {p : ℝ} (w : SupportCertificate n)
    (kind : Fin 4) (X : Matrix3)
    (hNorm : ∀ x : Fin 3 → ℝ, (∑ i, (w.weights i : ℝ) * x i) ≤ lpNorm p x) :
    (lpSupportRow w kind).eval (chartPoint p X) ≤ (lpSupportRow w kind).bound := by
  simp only [lpSupportRow, asRow_eval, asRow_bound]
  by_cases h : kind.val = 3
  · have H := hNorm (total X)
    simp only [h, if_true, dot_add, dot_sub, dot_mul_const, dot_total, dot_totalNorm, Rat.cast_zero]
    rw [Fin.sum_univ_three] at H
    linarith only [H]
  · have H := hNorm (X (Fin.ofNat 3 kind.val))
    simp only [h, if_false, dot_add, dot_sub, dot_mul_const, dot_coord, dot_row, Rat.cast_zero]
    rw [Fin.sum_univ_three] at H
    linarith only [H]

structure ClippedRowsHold {n ns nc nb : ℕ} (M : ClippedChartReplay n ns nc nb)
    (p : ℝ) (a : ℚ) (X : Matrix3) : Prop where
  chart : ChartFacts M.core.parameters p X M.core.orders M.core.signs
  pLower : (1 : ℝ) ≤ a
  aLeP : (a : ℝ) ≤ p
  caps : ∀ j, ClippedCapPowers.Valid (M.capPower j) (M.caps j) a
  mainPos : ∀ i, 0 < signedPair X M.core.signs i (M.core.orders i 0)
  bank : ∀ j, (M.bank j).eval (chartPoint p X) ≤ (M.bank j).bound
  extra : M.core.extra.eval (chartPoint p X) ≤ M.core.extra.bound
  support : ∀ j, (lpSupportRow (M.core.support j).witness (M.core.support j).kind).eval (chartPoint p X)
    ≤ (lpSupportRow (M.core.support j).witness (M.core.support j).kind).bound

private theorem bound_eq {L U : RatioBounds}
    (h : L.loM = U.loM ∧ L.hiM = U.hiM ∧ L.loS = U.loS ∧ L.hiS = U.hiS) : L = U := by
  cases L
  cases U
  simpa only [RatioBounds.mk.injEq] using h

private theorem ClippedChartRule.sound_rows {n ns nc nb : ℕ} {M : ClippedChartReplay n ns nc nb}
    {p : ℝ} {a : ℚ} {X : Matrix3} (h : ClippedRowsHold M p a X)
    {R : RatioRanges} (hR : R.Contains X M.core.orders M.core.signs)
    (r : ClippedChartRule ns nc nb) (valid : r.Valid M R) :
    (r.row M R).eval (chartPoint p X) ≤ (r.row M R).bound := by
  cases r with
  | core r =>
    cases r with
    | base t => exact t.sound h.chart
    | ratio i s b => exact ratioRow_sound hR p i s b
    | cap _ j => exact Fin.elim0 j
    | extra => exact h.extra
    | support j => exact h.support j
  | bank j => exact h.bank j
  | cap i j =>
    exact clipped_cap_row_sound (h.caps j) h.pLower h.aLeP h.chart.chart hR i
      (bound_eq valid) (h.mainPos i)

private theorem ClippedReplayLeaf.sound_rows {n ns nc nb : ℕ} {M : ClippedChartReplay n ns nc nb}
    {p : ℝ} {a : ℚ} {X : Matrix3} (h : ClippedRowsHold M p a X)
    {R : RatioRanges} (hR : R.Contains X M.core.orders M.core.signs)
    (c : ClippedReplayLeaf ns nc nb) (hc : c.Valid M R) : False := by
  have hA : (M.core.parameters.A : ℝ) ≤ 3 := by exact_mod_cast h.chart.ALimit
  have H := HlawkaSchatten.LinearCertificate.sound (fun j => (c.rules j).row M R) c.multipliers 3 (c.goal M)
    (chartPoint p X) (fun j => (hc.2.1 j).2) (fun j => (c.rules j).sound_rows h hR (hc.2.1 j).1)
    (by norm_num; exact chartPoint_bounded h.chart.pOne h.chart.chart.raw hA) hc.2.2
  by_cases ho : c.objective = true
  · have hb : 3 - 6 * M.core.parameters.k < c.lower := by simpa only [ho, if_true] using hc.1
    exact objectiveRow_absurd h.chart (-c.lower) (by linarith only [hb])
      (by simpa only [ClippedReplayLeaf.goal, ho, if_true] using H)
  · have hb : 0 < c.lower := by simpa only [ho, Bool.false_eq_true, if_false] using hc.1
    have hB : (0 : ℝ) < c.lower := by exact_mod_cast hb
    simp only [ClippedReplayLeaf.goal, ho, Bool.false_eq_true, if_false,
      asRow_eval, dot_zero, asRow_bound, Rat.cast_neg] at H
    linarith only [H, hB]

private theorem ClippedChartTree.sound_of_rows {n ns nc nb : ℕ} {M : ClippedChartReplay n ns nc nb}
    {p : ℝ} {a : ℚ} {X : Matrix3} (h : ClippedRowsHold M p a X)
    {R : RatioRanges} (hR : R.Contains X M.core.orders M.core.signs)
    (tree : ClippedChartTree ns nc nb) (checking : tree.check M R = true) : False := by
  induction tree generalizing R with
  | split i s l r left right =>
    have both := Bool.and_eq_true_iff.mp checking
    rcases R.covers_bisection hR i s with a | b
    · exact left a both.1
    · exact right b both.2
  | order i =>
    have hr := of_decide_eq_true checking
    have hlt : ((R i).hiM : ℝ) < (R i).loS := by exact_mod_cast hr
    have hin := hR i
    have H := (hin.2.2.1.trans (h.chart.chart.ordered i).2.1).trans hin.2.1
    exact (not_lt_of_ge H) (mul_lt_mul_of_pos_right hlt (h.mainPos i))
  | leaf c => exact c.sound_rows h hR (of_decide_eq_true checking)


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



end HlawkaSchatten.MiddlePrimal
end

section


open scoped BigOperators

open HlawkaSchatten HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6
  HlawkaSchatten.MiddlePrimal HlawkaSchatten.Threshold HlawkaSchatten.LinearCertificate

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 14000
set_option maxHeartbeats 16000000

private def supportWords : Array ℕ := #[844947903148555050534236265595249386101440071393355047644328846541994637519820960888346164195087131187023759400281339963572694370122285430126174749707017030933864966753966814827733070144406673372683821170668592685044962333582378948102468669964602191323431139007962910763317350006216765035196765208889552932152606485606502615562283772241590891189058989201313994644132805603317236207639543685210912329593804046512495,
  1003583686334441599062102861074347589505119143625834946656372204558208996683652771450114322670335069835746432945903461393620320949932429241428917600764302050360107020432418019704409979722363360471907039641612360350110971069559926723628982150307064844563927405407099024149611841483490824836762898528359738802882796388855736843805869695680826620318609284806814911019350709048698713513125623726881504054875643678345916,
  979867905151641902289079369595059974100517837762228740760252896322779143058564357784475112794905705834285004941101063588223131145483078735753862343852935749496577110526531058373521049081825893974906378987179893465307237717834803501930051146198079542786536656137909467588881395674764793060774707700439173013252851742926641506236683385689294252502848882632937825834551982630471165572849193498003048822637423451425894,
  845529188750225787712792237519537480749525602047656407872786668050360058741495977539105698551500405315956080072802417616719849281315703672243717245098056486253586184370217059783627735800415489612356964811251619018167778834007825801771607479852097425346442896179479138219739450931647994522890351277653583060116762120059974223423105706559164611085830449238633877511570312013104697579838021827191971336473416983612049,
  843729558892650704208431988906340148455919579954069679950383124908682492616063524386687460510737887344215269497100712135465950001789048841757824175103935910251950937897304822943429128454110388440463682599758183478580664712484081729107180313053930569357822799166362635659929876503268437030245057117356927263027294446694016124315973104587841007767649196511199257083499508283651098762393058536430070231039562393493757,
  1003280491854746632169624123925177975268549150903251463939830543000373154354094957108591391795302792113156097347906937436672074763356391824086683378857422847864140224034721826200912618886026635980434964144348194658539969806865005600034050403869938506482030457369763081932368980819504687567652286907218297236753652030015730339122582996201023927801818934042990044978426692441421521387136865315580555333076203496765297,
  828960441990759234564521615238653657456105600987807194934370899826204616224408918876908084801677984419926314524824965512096617842583322736063774113450272723987104067347871500339471491986235464310810902326626718859483453935837927344031156115195144470099719498854746857464139735432444099367350517261140983771809537587936472818306357783204673706806455244636439383200247930290956874507237794023286862125738860256680801,
  967429956127064736241703406050788045847983605489532422890064589531327492305480527801378331553514216829726224183637604465126587614897393085440056385708072248370177311933624055106114539692027204742239298702780698788042411960029962468174360483972283439381141690309801271773987267513313379587171001832369192176830833939869219559558939083628988487734926593712853342111898995897165435782532958751221194174103382506205338,
  1024251610418742401014447503102970952121785872648603446344892031626009516829050223530528982125791111874478881147195473468493670197353227932914465300185735629977715150685688395553044141598140963472688176710980192641001823400181520701198376381887376662628322623281269511153838573179075370745700636442156669615217723441005359200809400815805157951761996475623273190323040458371454419713632138781134052426851630514252149,
  910560898108686575849454607979301236094526779459913655429708107185493791478936718808845214867746390797884245610484421982754070391899108618885089120539069121548198772370542086398724103133724732247724274707331712215120656844565107167349673926571712407013738815226617927513884841069587871257926237856248783329370325636410801255044380197098134310602166054943298183957070153839648775029613800204043688026338919513686530,
  503456644159795821287887904036872633651490593737246254381135492348714744163038938827887283216070974262843848368270884689178809392880042255150721973417450809001358275939287148458543184456893882294094238855303685395740658795517363672655951105762637505848617802509578364813011118583038455403466942044985834562802748192116221714528304086057807134478117401727200062441543469686928236791702622053800940440870134934815074,
  991992962811783551705401017976182322169836477308614985498041944291603709001517871226500215084891873496313813357309286139522718527366944460849616786975866141159417684487372711403236549675456245446211773351721992317710712621448376668899530815325106896640536401786953030733072097959001561532615961904298933235117112257196090952625456116366810366638247294521249074671135357117726827914325346623659094528541355067979328,
  559275266224884777724044684555086940692648006580656172194554439786917923409826785795792525181048128550977846776301336242660718285320598647162798112682755729510657747971890001581374352461112893336627863337357181411983946211447771603744614561321633333665799459898470030982540608555522543311804855429833182586745926662493534440199048942698178775843820170092415864491885193284737193553618236030699864009002460953718076,
  467332774300728919555007821115636692161435617275572223910718163215135709326623850285445527015258157728023908487191366283079519115886723518785872005698470934138976920220519282790119990956501668459582993842368284204813506846020142048385862229752008247829746209351869200494925401010482173261456829400048852398461789605247965929693169094554820544988805360542018360744367924614545727266601448814272999290263134568974166,
  522667157589440344798500412965450871478220208856149791199340521892922895780679457244588091880018190529200812053967723490927022198046969061673823567725979544269746681381739937483086640499995259358167290274229938932951400193938958669620914150713978538949271754852860827863024196108473601215599406849978978576804899210677583180940943728137483488246503872456175874622610959568641014045261583145831326942829842324100451,
  1063191274204003196884535098764683457143937659831295758658238728673458481331775807058350688731676947106485369110947620399626082133833944248764080153211414253447178159601243353005594979173730941702019522235565739035778906837345760793335905987851971516709993225292985847852549654423429730931060221207957877603576121293981893522270220863467475403176249415722361637470536091745530368730899942384901496174134373602476216,
  569590330196056821611382322522972382851778150465334053163192439909889334255415065277492452030637008443842726484318152225571704608177962848749884253812035957066794314547932971674983902747871925697596600909391682631012736605923628417880267835430851572232426454311169813321280055987013443875711537870924836476257979661424754936077091526483916987717447071540085055544272144751754911536334926251155616932213787697267040,
  732752846775719782318342652214722750814714523731345353835123532088451054614546780527417650707233541799296577878603564515933491853203209381543663061423487626860286592876784610361927586427050038288305897215380506959445552156785057164075993172876801273212526196040965347023084840424964196208569725840762625602425323462342395834940346577750148043130509072680573642962781585800464828352207061100178287881203214138969742,
  572892213948785936973379478856935786451158912462601607289895293384907046673567089079433346521162069360435584544336391478656189525298563393222962679364594887169315417395054368262252922941043272213590810277538456133586332163456703065330674925552423052694109928975579957969568827839128326472975623004905207201928777936874393685582655743013158349060253403085398055036406295919748547620421660398589294608776779962664605,
  538530017156011945742208243355392814532688482108352555464503567604172689365125531686852313420095936067793545243806449496429028483350365043621606372287026959117570503824827062813661246377130611789472744667532970956037565190050237527284990558646965614916175366359397948345801484616807526265280143096938683675586424121106108759330710165660724108091765936903569222817592833244031147512068495598344303925819517427246240,
  797451407435512076442246497335073142858927338731390574966324638336706286006214788063448719105655659410956649423745872799596324942841379718112051506154643460763370372794406718215213857409826131453888619924110457179492211737071495925671743472444924501494216254582688380952849587310582615577668102305996711625345552317990998381129623139416865966179116310816132360663524567618962783889790032989956157106138516648468117,
  1076714235258563310140278244991384916185948076022448587820922609642367175281028805354994674533331378189835573118287581807036002519407022875830742615232495398433561153990002947873506866228726297038154559257115748647548402647194370486155910189008016722519935287345799889396231484765864395634481006331851143578145160362700386355136179344691373028580658655705202956106235646060119783081539338838804146398994569384793617,
  1053593961392052960732644192302266619281068261690172947551736371281269313639579955859442602657014558681886256991547412245198054801345183538263927800715741119447676878055347690233825550772525280534686702454723759543352681932827081690748365187168449348518857041548176920551100883503766747682813815998258226246789018729583521431645802702108456083796472985305486613138198209532491239119517451310690910712837870188285026,
  901651152186480341401123034751223212340760532952071094009210202503774856731797170723251054813903735211332746386940988748678178726377477831542323548204300766858135026595564597314421222693167478618765278948679731289870176247402809850472526587258001915357514337699114479900908805342464351754795085253020848470468732215435031737797954782745838524534573046756845559300951539654148283700340233012243518214895600173694799,
  1035375757043901445187367229038893615564264504824245097763251635040239269301482084006071607781704892781589758223375272323146927732240969434345287320228965432857824705318573363964184304909997142786934247725178087000569447783143178628239723583327511822463698710258725822244352238685221706412467319355026575153868197900134321841742635499420579481434105881361441089005402887152960615262993512205355070020822975018279676,
  998860166404903608252957197224318877195619855496640119308873169545771187718662446470339291672010235628075964577512440023215926216095116279782923380220831851579761805700435184500395212309917451572136503848994323522136258447946787231572241494752972261824399700999335895270045274274243715792845630128527612797500571546360030100420406991865420950649605291933023163900888943166221738275000801620765053833393412355788178,
  728447167038422320283927145090278101765309236654249726648146926054352105213295569671236175995187980990059112142771964746520190892154735335085598687260467360121303045633281989797636726075521667503087903339038262198798710758863749700639860229670896895606646096976302516517420986630932317662924509828439467314066635432364667023067234497352567928396314160922448587941057892304932817669232444698402023078768594695959192,
  1140537794579851793231513750393150947373712192849785229761604164887592055183195784590811011860384400560808155238070023038304756905125884731071178901171601114326872498311345034491770252869139380035907853687489121804977831404710900293702833896402905633548877266111778058178050237852638550856403288256301946495926606692899447205531698891994796098631170430379795680121529084985061550244147691189089840289964305657865325,
  666907653911474483131444611929288954167320340959740059992744776628556354533411014722785042931868395206651835223953178269419849278734605704752621016714076283233507680462786858603342978392179083955119199944765332703216436909108545486237808217992601044278258698491171097112356950438042700036863235466500082645961096821279483382046371311646384570532111328258582848615545315851197576562589151527726278741810472355761159,
  1094622917412988135581458135977563113217607236595260443727242474968237847022242937442874027623610462310168151634469952126799318710261931796003646001798312207405733770904888973856867976416761505490476586180528394157571979121700704377199426089021024498149789012062155361098088690649894352032860635379767702055796488177785272468703798994086689953938111939291311547874640356577031698190420835511222823359958986907125230,
  612371405851760965294869889303260133647021921855359445925450619187325279954094122679326343451892515235957917828482366675974472564888750106892507750285817667704225001454007932093143658316712693181720108915773478234872605608622036526329056733494354799418541783200816913911027461304515860381265664214841914228798399481986982459530506451370110009404569393746851339070901722570049823331518146334396528859144088470393148,
  1086996098381121919470767701467674074131111301316294141978297018675642001103190373248074686871101839651625332255783117312769447829502384951876255113074636163300048997742153024695677710186630821806215722510240651388484878022907024975342314008822019072278310257431921964029275855912800875208991539502583682203621478823664560330782389966371853327200199848284228100349268028392596752572567780112718236213711303405196336,
  1041163019141458740308433222886241644039311064374819274168210623858719306723141484692807708499989000269640784529723394573797811777734657116410753167094980161947843159451681964019324629963224343041487552201435142160269223591971357144968312047610549635809850139357236367167686430481016406178662058357711825167882573716362206068459709182470003795549488099238074981717715443921594026099645282072931998183321634308742929,
  826047126924072528842925999463311798214354465863801328738692723385679944113934931283347883335237155342704537156210614614580835526413019210689209763737908135012557002688526915620555762940270977057550900105860412899446051081860795540853287517026532826427534070158529260585292920983302558037467651131927255725242000274296994447821359622763744321550521893032344137477238595745218248581710799292888035126342721061015103,
  614379186198242135312262085284839643219209952196977828364566207397408533700206356065522671489467698972758017070921937958116464353527596184082136706160115661250577550472839703560422394737778422806266841695302382124666954828226297588755840234534254844139955644221207262247093952501828320448234329009401316281730376942711781159665409859479749703534799577705149766823007560168992751103018162943599007320924278301859658,
  1085393313568106396000618676251315609231182258960987644757814007185516033075103393265241882298786589297096261853840161308136274840337713037070355949909710173631972886392324905221455726618657740383926347663748985169575577153542345286088529407667813225434013203642778335017909301212952860126007404726147376334308805941284967628769895538749608017088378064037714363263479501155583866140499830783104014582988423640739777,
  1097545391905447664058930336443839648989256941892632657453930630878708534331609265651108138583794344667920151571613798363112569903406568418006620589527442467833177931641204280063931708199710412657627380298234440423985136561860445638726310448384568878613196399272290288101725695326384536249927129128576177505899038577388073906795650316792736429472783396312308282334606597404021322369373974883496691762640768318762750,
  1042904909690406303323757005057057792713235760194883066256785729152351977948138748731424935425061164669903043892905957666197955147075544846436965135711760098217672479888063477916946677426743383612831726984816911111398532618066305831147569787078120703130826298036230741349068808299875294775460292165689368664848116704800869967871075624384405518469875017024106604291350567799977464724870912757895738917141965660314183,
  821633296792837833478431605870521385834687585219785078316814352891301410830818158329107175134982898894478578943281531954605822704384547003336991378930156940929162250881440634036173008392717637996614751556216890722471365517521731852417169655599755701624827006519405699342348723846146610238870606940579082983646288077863121904353904875512763567433570137302573140714458258742482592345900579707876123448315873205490491,
  971274542325276141751371466674218644628909563760688001636782595056593294734844740554685288151072481066579366660168634899311913578691050258225022011837187247662768252274245147308966666650415977245458277344779946568936662092716141255819861618439627879213212765721133248856201452425051724546585698666059909287527141938840935149365930027507537425356149285742025430814872638457689819673977324890549122588957791993571756,
  914514205547119887663084030596318173856519655138689453750723811720227483446016082656821173373463524792744037398074094424748317019053530339243435966008384214242262731690446675161229526631852692537976748133681817488313269447438113701274907925040534203908569112465932424233673409186238590837289226833341325631751903847046194057983529321647964696092372338477443486035770911386630736999757088114275052386474079747536368,
  1050927546868403091897925885345677403365554581558474693348546800025357157100105693977898808475245302182868347232252112507471082202613568792630859710800096250699072571986940910279114394972246338737933872521784268147797940204187557870100058999093655733734907689561706472083485452591195238598575733608972197954026108075675737421458988164188166183667855041196600688552584858195653651356542485922982951223030604519344315,
  832286107711750412278677526843626175438081201851182759458034472373545087544803130128575610979122844822565520532156030831386818871887199029319405428099448657486992583563418921865003326535843751414951680216911419682581696957529842656399899542492666846369938802814397353497172117653818922015336372104495286582058747905886752653035176920017428195550676930291685132674823800493920526331168476286418267522396947649007805,
  23148772901480717684287412193428923154079692700582775397682898454769335358920755829180181182832050565444]

private def model : ClippedChartReplay 64 692 47 4 where
  core := ⟨⟨(74512619/65100000:ℚ),(256391473/108500000:ℚ),(877/1250:ℚ),(246134953621/1000000000000:ℚ),(42795567639/250000000000:ℚ)⟩,![![0,1,2],![1,0,2],![2,0,1]],(fun _ _ => true),
    (fun j => decodeChartSupport supportGrid310SharedP127D40N64 (by decide) (127/87:ℚ) supportWords[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(4011702347/250000000000:ℚ),(19887659933/1250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(4536743197/1250000000000:ℚ),(1133081093/312500000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(4536743197/1250000000000:ℚ),(1133081093/312500000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(398758258517/400000000000:ℚ),(35580280273/1250000000000:ℚ),(1133081093/312500000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(4011702347/250000000000:ℚ),(449788641/125000000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(9938245791803/10000000000000:ℚ),(13258190279/250000000000:ℚ),(1133081093/312500000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9938245791803/10000000000000:ℚ),(35545842311/1250000000000:ℚ),(2204839591/78125000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(10079892343337/10000000000000:ℚ),(0:ℚ),(0:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(973553671007/1000000000000:ℚ),(304580313401/2500000000000:ℚ),(19887659933/1250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(4011702347/250000000000:ℚ),(19887659933/1250000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(4746728884449/5000000000000:ℚ),(546659254573/2500000000000:ℚ),(19887659933/1250000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(973553671007/1000000000000:ℚ),(304580313401/2500000000000:ℚ),(40203697613/625000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(344697336871/5000000000000:ℚ),(37314200201/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(4746728884449/5000000000000:ℚ),(37764899217/312500000000:ℚ),(284315380703/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(37764899217/312500000000:ℚ),(-277783563/3125000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(344697336871/5000000000000:ℚ),(40203697613/625000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(666645432361/625000000000:ℚ),(0:ℚ),(0:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(344697336871/5000000000000:ℚ),(40203697613/625000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(4114022568767/5000000000000:ℚ),(1058326099669/2500000000000:ℚ),(40203697613/625000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3579740796891/5000000000000:ℚ),(2013702761249/5000000000000:ℚ),(298628512549/1000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(273719829389/312500000000:ℚ),(198207849553/625000000000:ℚ),(40203697613/625000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(3583033165853/5000000000000:ℚ),(661910400563/1250000000000:ℚ),(276256877347/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3579740796891/5000000000000:ℚ),(2013702761249/5000000000000:ℚ),(298628512549/1000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(4114022568767/5000000000000:ℚ),(1058326099669/2500000000000:ℚ),(37314200201/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(3996654377497/5000000000000:ℚ),(65762106293/156250000000:ℚ),(284315380703/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(527121500857/625000000000:ℚ),(2013702761249/5000000000000:ℚ),(43736028563/1000000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(3698186634917/5000000000000:ℚ),(633122033297/1250000000000:ℚ),(43736028563/1000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3930830838097/5000000000000:ℚ),(149491738931/500000000000:ℚ),(81859240767/312500000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(382619428119/625000000000:ℚ),(633122033297/1250000000000:ℚ),(298628512549/1000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(4126287366729/5000000000000:ℚ),(65762106293/156250000000:ℚ),(25049402239/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(4261469141503/5000000000000:ℚ),(393689468341/1250000000000:ℚ),(284315380703/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(7227791931497/10000000000000:ℚ),(633122033297/1250000000000:ℚ),(6050960643/78125000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(2877560714479/5000000000000:ℚ),(1449638777067/2500000000000:ℚ),(81859240767/312500000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(1518146796743/2000000000000:ℚ),(2013702761249/5000000000000:ℚ),(265472543203/1250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(3/4:ℚ),(1:ℚ)⟩,⟨(2877560714479/5000000000000:ℚ),(71394701679/156250000000:ℚ),(962197476339/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8895152651119/10000000000000:ℚ),(149491738931/500000000000:ℚ),(276256877347/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(66122901403/80000000000:ℚ),(2013702761249/5000000000000:ℚ),(6050960643/78125000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(273719829389/312500000000:ℚ),(198207849553/625000000000:ℚ),(37314200201/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(3596657838717/5000000000000:ℚ),(658504232347/1250000000000:ℚ),(25049402239/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(4341309625557/5000000000000:ℚ),(149491738931/500000000000:ℚ),(61098784669/625000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(6973969940997/10000000000000:ℚ),(658504232347/1250000000000:ℚ),(61098784669/625000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(3583033165853/5000000000000:ℚ),(661910400563/1250000000000:ℚ),(31861738671/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(4387695962519/5000000000000:ℚ),(393689468341/1250000000000:ℚ),(31861738671/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(3930830838097/5000000000000:ℚ),(149491738931/500000000000:ℚ),(81859240767/312500000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(6305305560377/10000000000000:ℚ),(633122033297/1250000000000:ℚ),(81859240767/312500000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(7048878598757/10000000000000:ℚ),(71394701679/156250000000:ℚ),(265472543203/1250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(4114022568767/5000000000000:ℚ),(1058326099669/2500000000000:ℚ),(42795567639/250000000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(22876339/16000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(22876339/16000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(22876339/16000000000:ℚ)⟩],![⟨(22876339/16000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩],![⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩],![⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(126914436931/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(126914436931/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(126914436931/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩],![⟨(126914436931/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(126914436931/10000000000000:ℚ)⟩],![⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(126914436931/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩],![⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(140820384783/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(140820384783/1250000000000:ℚ)⟩],![⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(140820384783/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(140820384783/1250000000000:ℚ)⟩],![⟨(1010143301691/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(140820384783/1250000000000:ℚ)⟩],![⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(140820384783/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩],![⟨(140820384783/1250000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(140820384783/1250000000000:ℚ)⟩],![⟨(140820384783/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(140820384783/1250000000000:ℚ)⟩],![⟨(1010143301691/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(140820384783/1250000000000:ℚ)⟩],![⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(1010143301691/2500000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1010143301691/2500000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(1010143301691/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(140820384783/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩],![⟨(140820384783/1250000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(140820384783/1250000000000:ℚ)⟩],![⟨(1010143301691/2500000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(140820384783/1250000000000:ℚ)⟩],![⟨(1010143301691/2500000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(1010143301691/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(1010143301691/2500000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(1010143301691/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1010143301691/2500000000000:ℚ)⟩],![⟨(1010143301691/2500000000000:ℚ),(1010143301691/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1010143301691/2500000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(1010143301691/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(140820384783/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(140820384783/1250000000000:ℚ)⟩],![⟨(140820384783/1250000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(140820384783/1250000000000:ℚ)⟩],![⟨(140820384783/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(126914436931/10000000000000:ℚ)⟩],![⟨(1010143301691/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩],![⟨(140820384783/1250000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(140820384783/1250000000000:ℚ)⟩],![⟨(1010143301691/2500000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(140820384783/1250000000000:ℚ)⟩],![⟨(1010143301691/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩],![⟨(140820384783/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(126914436931/10000000000000:ℚ)⟩],![⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(1010143301691/2500000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(1010143301691/2500000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(1010143301691/2500000000000:ℚ)⟩],![⟨(1010143301691/2500000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(1010143301691/2500000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(1010143301691/2500000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(1010143301691/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1010143301691/2500000000000:ℚ)⟩],![⟨(1010143301691/2500000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(1010143301691/2500000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(1010143301691/2500000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(1010143301691/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1010143301691/2500000000000:ℚ)⟩],![⟨(140820384783/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩]]
  bank := ![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(1/4:ℚ),(-1:ℚ),(0:ℚ),(1/4:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)]

private def tree : ClippedChartTree 692 47 4 :=
  .split 0 false
  (.split 1 false
  (.split 2 true
  (.split 2 false
  (.split 0 true
  (.split 1 true
  (.split 0 true
  (.split 1 true
  (.split 2 false
  (.split 1 false
  (.split 0 false
  (.split 2 true
  (.split 1 true
  (.split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3355653337152037664798863682422601713073536462705601256640959318551598319307880284260813541845833752545545454910011171194154466373368304208165432344021614579461478461693934751119032809368713364498467952130992643217754809655260805622349381610324224 (-104836262833947443840589/27125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3357890351806543317143870167979477933309184819793881539642148529962103267306773679828283220583276521759017178528607242087656985758171585100488259795317325888363462014052691327294025834818461290616022928654400792819846181893632470803285062277480704 (-104906154326399114245293/27125000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3357585029676925586881768940992773413256475029260536097681016686635680625583728729282847839420576756290793384636308902884921930388769647121289729427923798800529612080902038739409377495824226920271022152104673166924025606413875112749836289081426176 (-204876200741229269331/52978515625000000000:ℚ) true)))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3354752009138618540079254519117429837995416314788815144460153494976319172567023503681698476688736415069327543544321266694590480693165130936260220959197972225538486654055538289347652373808131307157548886613958524718207872628322307727080094733517056 (-104808105876272430704529/27125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3353340083129387726170768548070934330938759955925730378193013377195783318676374559456807566265542586242066246942898593809720984947089822491964410745136348444253641779997702619762640369370434044749789192203051859859193296726082704397124171395842304 (-104763994337650688893869/27125000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3355997677584860971116641335784589287991421012914266440482868844720238805986224869701490108955348477617193841922159609869542398933142128698986091521649028098482165641114672845401489364901643260191894951725234529131943268108432889104651047032668416 (-26211756084308496734043/6781250000000000000000:ℚ) true)))
  (.split 2 true
  (.split 1 true
  (.split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3356139529173147560660689868165515172254772942949541887380164141744031976788360340807655245914065861543806173823487808632256012934702197584475683404279642535406192144866760642624432488040588468358046553916806302926371042553846868755768184894181504 (-26212863306266169256749/6781250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3357901525940104613821697466079094832155160551356657265847749931184743192764863409822328648487481317327655701428958137963523674225598013859717791481871635403229121504925343497404767550767609224976632442924544764426949743258188516969470818383925376 (-52453250673021793741833/13562500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3357649365597430416633771616000794654712338493207467669891563090536559139131138335920290734522842435122058479307204901550150049825239682757855456771075819844082264223852461950291541184427050478363732401878390172840647920378020070693488470823686272 (-52449311918423512865991/13562500000000000000000:ℚ) true)))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3354736589355242338583710569447086264179937364495633736685832370731445683512536824684284993236551488963641934234030195373140166504206120820103044746580127667383775096031886771925779386320104581854779959107746386090312867605774531878904671990087808 (-26201905908665166919593/6781250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3353341698039132786256653241559464108153759709622232131348437293738069795957117176144655853773733224038156000196521516603064210765114140655607162614350545821289405827301297855240948321912274724039506425780835269072521949724102438025849653363445888 (-52382022798736045656669/13562500000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3337563118183360363617738477072042230267067481683402771726288157117862306531941061378904105019413086796765230882747924086788368584614286254538958746012261009600047034584936420251919987068887700304417183254777797597310221890430032927566920117661824 (-26067773714212800964629/6781250000000000000000:ℚ) true))))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3357223498269392838578155440160950124735006014523281615324168898215442906815321940703602823292153869592198782984783146107331098596024217538188810627141471343073637948514185445202368965254250787186740714650682762506829197716827541529807495335592192 (-26221329306317540913039/6781250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3357397830381108226430857600887560218947840139017813490749261484060084597010068526105065553348212101800052348797156551926553196436246443377028449039927353623035433230442239365846682984242959740173342085290917534966770670078493863424240786554044680 (-104890764447022713840207/27125000000000000000000:ℚ) true))))
  (.split 0 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3346617109671298815820461081065396794576645248585581719953861013038182777473797565730306887661687116057362982187116183014586801686660297126827963319603038457726247742858736235821701711297205923265804782471660471004668858321737641892381236452999424 (-104553957972316846594491/27125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3342991897762047865692414474949922928531453649575591634585609462621581639864237675912333074611529124439391648441255130061180137974614567844801363696695384960585855900911854352859856074455917286556433105694326541182235731504328871445004195255894272 (-104440697661532890101943/27125000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3346376097415254444438216725082678583423773527975968906471963378331369742095260987716323498782046064123714274150211891655422859411175698387628477297873554924671074839183479692779780737844893310023951368113993585230246978757852485632636579345318016 (-10454642930527987526667/2712500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3342946185397478818375815789136330415329467088586084224911455983223475806174630165957662036813614658955118288689811849334768221010787872586605190428440942478114188032116239049157682549240597222570756037392512716688689695451640136602417185023148296 (-52219637255709565351557/13562500000000000000000:ℚ) true)))))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3353151373111550893385529946231238251841080869042321303849480709448647173052859512024939480841026262980864432445495604200963954630767692301648982368314910531226796313889492309918120781108517057096092192229734532080523343360396971749341599275237644 (-104758098729940560947877/27125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3334943916904739101403637759208393507689563773051640332659653704303085330468642634687663786165938653791624017019276086160853349595270638130779322337388403618845583820364541793810211548560228699997821699585491526295003121274932661606114652623712524 (-208378533878912095731561/54250000000000000000000:ℚ) true))))
  (.split 2 true
  (.split 1 true
  (.split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3344007415522630739629922001498997824174949981320472579782751419378563253518360331065699560618764570608431531327450632266197254284042696450838981307517909338241504248302932735885625960449481009642106057671336541034103283632096493653187430507597954 (-104472425205855794578563/27125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3337311140169205129282401987810341244291673913608520220189881999312447232663827733703139938228844016302987479153179436228992493990860921315952384427717811103173736842482930347457738535291492281349090751682379446053472131172716953630242973028040834 (-52131611756008043363721/13562500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3353080134754230714698626287550708764785757867320356842734514105742688907702517343500322472786590539636279877128419767715985045143144676744919081026940230371803516784152370732068367962002456576648810844542477175698626245088283591103531148089942146 (-20951174567498118508641/5425000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3340716489930690435016564174002081755519118844654107958012544360747684003326325232108837522336893267141363703183022459662154870850735920421015487667586793341786166877423629606093606035226519650237105805766296261861483401358793360886290827531370626 (-104369612092847073924051/27125000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3346474320393482142075078101160978722485049050663564390932824784924228882210222366214599947332025132414547739355492928409307887612163339685723657409334963139827308363290629764881782992281953174763399253332942560279683692424806167661360829019013389 (-10454949586564378940817/2712500000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3324154783036094108293097750901717313389710044120194919801400397746456768560842918748988462699729864511409096769832516780768205821558450959089460774874944586530576082635208026041605768365605986058046175034272479037787139696642091097037071926509839 (-103852198284090771613359/27125000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3345122536748804037727840823551264927537918478120686158037994163532887309072682950390649271813320900012459769858779575531316139106856414051959553699922859990545389774541815630610176108039624360934076807979840199027050904234249017788368829033787522 (-104507265117872584300377/27125000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3356591860183465236622859497139636142588059505817895414450532222106152179461015192407951621038669304599343302465323975686158429881149454220165356951875757162176516330837799488896720230790771485014134182632001404234827665629334205256020954687291665 (-655409899585208726061/169531250000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3325723355290634829094972804301346014223748891065272687686728189131471253886755738136229625308714880130254264196634808075580071723258066567061445164659193948794317711490976124510812365847407028236955280220939474033617121658307859947821632567197969 (-51950600899988957630409/13562500000000000000000:ℚ) true)))
  (.split 2 false
  (.split 1 true
  (.split 0 true
  (.split 2 true
  (.split 1 false
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3357199561139455617633379000498594781338222220570673547338320467284092772919043304333258687193393287957024361762621336939595908472287102545956649562593579660501892606787774989789534861629430525156070688207458387388519767623479566845860857363382540 (-104884570433229787714719/27125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3355449572007864459521888154231379219400092279719871234600709730919470803640960127740649265032622898041307913895669100035597567134471876421832281708530187112143382002709897088664361400849148938489165010050978897344798905930050921512964802482118785 (-104829898275404091020709/27125000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3316841039127411317615546331247817239646636169526347990786097731166702156121124293382993995012116391505620943300329363735578572757106124828428720450002418913165436965700862763979306096446219206250088541541394236708129498794733618214749162430611727 (-417369944015725381958863/108500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3347677428153852561307830124715262418961475532227964019804688387684527999653813863817117750202636768612199452341332565206168116828651527147548217361959773142057942059403250482754393087007155070037049582863965227911735025039803641967485517564297487 (-52293542560579679679951/13562500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3331503768442931886540694807004417291303523307099740038855411505945425572424069612085471051645489716458788157548084905845859226123257673694367631178831238975540917526990604248500279604682641280123195467823143758732749693058377146391747964877123714 (-26020447585015271718957/6781250000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3296242761136304396342320434835058099534207770872613539031473582498419498966812018446300269094441881040682929091669935577108886712202540988118518559404821534761005448556335212375946462866342808850035545130174064725752776023586534569795887692697873 (-25925305306332290697569/6781250000000000000000:ℚ) true)))
  (.split 2 true
  (.split 1 true
  (.split 0 true
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 3355808889426229667940170799267348977597075178762286478042095397961242317120344140992363076766077054683580382040281775626595828442779371634150448021903770750701516410993843502986230233631482256164358909115597103801928505120438377590264457754657039 (-10484112409006887981249/2712500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3342032302763134936352626213951580824634305543522397837936269024738606587711327329841498337648075930636999976669609483456279092706493379262095547770696707392360387143138402553533333973931265897177357150068104848036995812308278543570155641615237391 (-104410720546543552230189/27125000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3225433344682219515664617555920892297483820467676068548044833376972972212409991296265403194689160433120999246695764868165933036433142753420472637708215381054144443172205622336318888543246480685472622728854588717219536069771400665005163690026442882 (-26063645723814582891613/6781250000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3018792306721351382061416580627018575522668603241596172726589109367222247448546966670832547787511553994407696170020888940810364508155845841504568338945478648913769490217999016000605204270737949825349232614583236797174244099098979841526724458529041 (-20838852373724745480669/5425000000000000000000:ℚ) true)))
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 3070824568485514859332453865495897562440779385229832623331447935567156124945516480569687461983808579388644213912809844767621897025883197116522685264975212264689605822379429957048086044158041599819873983820337520515538936587762320300565704086995217 (-104521104003178703592093/27125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2557818742243529990789126191338616757571985089510004129327344705664044582409522884990216726734321778472853882398365075737879146176850283779530071752204511617818271233113837989426750229216533878953733299196740480610443335451108352901081642560168066 (-104717750017954045088801/27125000000000000000000:ℚ) true))))))
  (.split 1 false
  (.split 2 false
  (.split 0 true
  (.split 1 true
  (.split 2 true
  (.split 0 false
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 3357275592132149370900626757783170186044312942259436942107936405123915272699065482792664429572510512879674082449911043119248420443528263360299842602421945860696551904960873608425297419967966933828478660816838800569098650496299134118741670652203136 (-104886944431071287674527/27125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3346430952252737454427584250478252263298195924618984838411321401413211241341555379764329289313258991137843095597174626780749343972300955222588891431128558579218738469311083222145164125125226031454006474698110189150900354221319814930561368109326464 (-104548141252527794442063/27125000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3333800717086539198175821502332459235198739673496973997295669805783799610342659466519830969309362828757984862690817923095666077351920847002690934239703387689536347338863788316491361346155382009131054097042858774092475471093035428601901914438434945 (-416614206073571045973/108500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3344853419853802515924407432492131715128926265148798219907247905382956761381421965043800776688699140143526721149349150006148844633448835526211502923432892010206690823925859934727391534680907802082801219016750148161120141898207653213273067702534418 (-104498859909738976578969/27125000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3296872575937034659112946663180333488079161215893328281705656552953234587809176015197160173306742160435160158101241254125040816057815934123023698347857111131526932199067551715334651481428574216722008077266074548833524041955412496845154356402929938 (-2574996376455795366717/678125000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3338160843164632646231873243318214300517117908812606393849282956575285984430120169414114931408199629464889011417540326483123623481558664520046319615458625670118493814834563120308451376387500806543104958802996844512286146331026085923163427345613078 (-26072442241292784057543/6781250000000000000000:ℚ) true)))
  (.split 0 true
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 3353850941594512533417619174940333677398237817870476825488085665922769254368052166164823022947581456366557535704984241638217414210986238006258358371881652516402380430377563582744900336366607513244942790036312962630335370136757062485362111018254617 (-523899774095684577819/135625000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2957124920383264132968497150423144401512706465158331709489203677190664581991902049000025814245241288924073888737221193413272993739511851946331910550976355014595219520535579003065343877133290357807740190132933281408451518501580538162527174801047833 (-104220751514524183196477/27125000000000000000000:ℚ) true)))
  (.split 2 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3345868546910414309416380491372738164183264244805997017052513596674057677426211246699981901270561453809089363962206636905738238828163185144858811915953161802686461341945994119334937175221605694260979556097508755744756656346973435266745279827230848 (-104530571476276567293513/27125000000000000000000:ℚ) true))
  (.split 1 true
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 2583925815986519990393530532486861831602167596342572756738216018644334572774104731411406885401221710748319378216842967952143475002927404504909528606605229939490631203905097757876256352444564555212550917389201563788671744302090334271331621095014684 (-83809727830661776300019/21700000000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3119000686246826444388164639913462346920142730955506379821907652797038456483801223500324924827146153590041499377875953057564639387957635275591302128154359543835659830143333705002524670363393237200623798932746258291909352084029627476485033511075969 (-103916565415313593295329/27125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2365580224753712284395456802229436845676399500347202477016647816981185419306791924480909932337148055118544994334481548835961795491799490312264919125496384123695418266765002779198611927229202493263736465046043952659548742960500571950721781159162140 (-209176933939290484511349/54250000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 1808788829644359170368409430865478128784327762765734901269737211303399705772713848106988973182330831203055887301518479899621183714266365809334216882724708725465691431584871231336793895877567208800300898193017554020696378841818614853128471097032992 (-51315542748458665831179/13562500000000000000000:ℚ) true))))
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 2748277446865328275684462617091122044789610901102849821815438859050145485130404800402343221434083443891603562018113550642174692366304333329610887319637463598214801467933603450394233980287324317015338002111866972060949593221073800865700363878351126 (-10489953026885894205957/2712500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2295102906674701838365191242101672027169534633213063676924569507725642919100477824053035623084957256067637415808442499495794447627256339512268716004035298945055399698009978904200727290293280120519629597936703508772398987045694662023550720887046422 (-412995030301678923544893/108500000000000000000000:ℚ) true))))))
  (.split 2 true
  (.split 1 true
  (.split 0 true
  (.split 2 false
  (.split 0 false
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 3352622359935254286127387159310181649258060932997896794115940260202290098209042249614847573520922983878633624553844985237598314819227099515472653715930213810940700755980503445495341666633812341269931492764767740730117751268531831951816496957964564 (-10474157069139499521159/2712500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3339662032007697415910896728370294339515375092623468764387490078498241412646739692137149345391500197897984761445732533647864463240365530148851686692734198081064037404595013355616456649909288598690394981944524890274823354667296012608838573102547235 (-208673338406673290836139/54250000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3325829913286904237149427779909664659076260142825341544000652716431242405985611950150229265696104176820231214794498318683531966314525775829649852518127279982664407226832601734552922759035863467889271405411301334595290431948261848167293641531494529 (-2976009004806436242511/775000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2615972006834695114213114439877219242369381000413568781086417213439067170685009264309558037253768953398595272783684086026337574873627845491014762510262644203507148404468543388750132979460944978882069951428273402594702648947174276948291051727307029 (-418533096697560768997231/108500000000000000000000:ℚ) true))))
  (.split 0 true
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3056041424206231872918820100813232827216178019882152909926229942065833207062500168657884991422304123809222314362034070971030733363161251716908866720711413367967692202806918756934372644167579011994767650101467734398536307431214561132527250164760869 (-104760983223463201571847/27125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2628459452723077179668952886689325719958662567831568267672702564719189602628816476199374534994959862131782444036454584585976230983946765020222750871568364340977305588487436847672311914676281827208046593546517910630594465645021393045295611268391041 (-8386943134043231374609/2170000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2938493498274405361901023637388653450240716274406046560900700936756260932545084559397765089599188616697380640368686755303291019140157933262093490785233009126940525137115648819672445709562688280288321880116212305916797746461037744081426727020347671 (-52302771508563302761533/13562500000000000000000:ℚ) true)))
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2984076670063924989158585247751338354197971570745876661606920946987970046454148538351184929674753139313639906699771058538036312707166364917577959207538606653046252287320130270487681546788674398317166373506983780473395072862038684633903202904129831 (-41945078575343232701921/10850000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2588418546992260786127187008126407678550245538358849458988237071198803665785489293521093717715792405249041926115332640923679471931222913512598678619290623047682459835288299199913833814552106709729773424420162002211721628293021142588881526625271939 (-208276758187021765858947/54250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1312140554448826937692899547110789778670866456146610136551001549687999292257711498700209727603015704741818517010495257382430063344882065449305338763946699658398660144096465889672058675833603192783586014228052688020887385667088822813608195488805160 (-2597073529305052079517/678125000000000000000:ℚ) true))))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2852750490465395876848683194269868577836910586838502405573513832991609036325838723416606470786585172836064396355935975560461890229207917913689595888354871148183416437210868527642119300897628613836374619262936003002990659421150622112316033163600000 (-26048613551719140002907/6781250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2399022895780811122487264167293998360115102643534885106796149834575030889678102572010622955120142574976559030783903450604727397298105649394650597507944902778178076362297982063850433165159316727803887990648103446805070065644970400349559419947618433 (-208209273165087110629073/54250000000000000000000:ℚ) true))))))
  (.split 2 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3238672478963250789318531859506027436874597056386702044045025965914257815045370861212208062999706179023724572135434198386796021598162760265223486084034458718318948701164328790695381606709384985511198824680253384527902924917267829567680472883413122 (-52416506790140425269683/13562500000000000000000:ℚ) true))
  (.split 1 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3297995276820239810036547849978631177543047870003636135676587598228885963431027919344759652316479455725585592044002084898834030329523911186773830759613548120673476731149286461951662473822156996302585856103613465751176241924619984817897074614808705 (-6510044750965771896943/1695312500000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1311955673329902783514734258339263757103998265364597923705799452622168927557721852551480424163935282931834354085756815863376331615357982639735666175133142283871748089029456838980539427459452459996362323148264285027720529728734393811441768357024028 (-29965329410660675968231/7750000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3035847602965569482176496472428222690597783550535861028368817547175710920268011701039668871148543347231907479653248456606273314622256065439943583087527492712798335682122083080228004157429794918988139603954497721952026651370829556515948241362100353 (-104435303708431202882171/27125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1766181129060854738856605087535994240327303118696021680762429103314919828858650073816931763999178671728475846691946412609361612516614057063501559166312910593472712164329165898901053120030972609239123361971365039064541477285936955309754706011377948 (-417815675060408476505187/108500000000000000000000:ℚ) true)))))
  (.split 0 true
  (.split 1 true
  (.split 2 true
  (.split 0 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2495847752873296537064584112893314936022225571326564163102723310793600398008119298654494886904322792271767583411082875019349046591322704163034779736574431185991156468892156724374351259829037765928503363253115607520737248228792493065226896930664747 (-208321747273293863598103/54250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1629179453349621070171210320436535229169403027886831190516455300328615267400797469101455868524684798310546413356671072123961708263083987393773017905219713738917640056827052509694541847181437399513696556703360290100592356545204413006753854182433067 (-1860929562539907127687/484375000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1883444726689754899394210345210846016187287232863522635893489520791560619559350502254347362627862636465096965671362535686785532348871945659752094406911678337594215179847904370136601579285157176451556596946542610382847883848642631154962782354207020 (-417875899786662000969423/108500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 956141463047039655372807865277879937453229810741539418964002776174910688308746412172267404302212158591445680284582734453273372103872890896006567220394195823905301542460012641947207078207853930571604629181735948223325567045975875845157480888807724 (-207690319700719310509389/54250000000000000000000:ℚ) true))))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2540435645367914270124591906593800710882355851664271430750884535358974277822706576948985133124816098091663058307234025152300773003548000723144443675136224390120760175640694778834593654702729142926030494168975425266009719757930262431990766264205611 (-262037099250684556017/67812500000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1992166389454684314782684467619103417512450075047946644898368421885196413308997557400004757015004862335470782953005330722249254270849891543431210268652389298636189081755871179729817593624306069686519541388041705444757921933765780067222698682581292 (-104646256947018076119731/27125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1342624502446786493174146891078772573439916239013227251432564398549284207000498552477941185411217228917173197162977890973528741390619852624170234491403618196086190808378289886416010718063640337012388473074952498175821295005634895986361127823704364 (-207659816660053328917189/54250000000000000000000:ℚ) true)))))
  (.split 2 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2560850995759950999819248526824440839226164492572567337419272646535684969704199786390607234053109967661338368402486514264928278556994007722207719664702140824219234515363010720369309570712374655092689106300704560049501394290694307382245540380361003 (-52267154482637582880971/13562500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2210844469766538221766452032922540970432883174681717578510340938322532179802594209813940602542384973999792966922238637759769407695349157506073343875958857507067203165131647665317656160904404735230104800033240577836597651326078648512960551503348013 (-104841145817661699215751/27125000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2300523715892388128288232739449021666759790213442357618019511723717720560647716939012548191484372854765858889341334293942423778514987197506661738444180338883754174469948497167685288452922112956391338762368107952162161255653619658434837893335040289 (-12997404001264487894933/3390625000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 830120965229503491254764198175030490989012760099290713874662427858473502486421929878816912599218094409231844731421129075636850304056864264616163319139880301696655970680641107533642050369653248201048823406313262918629695327845852444985783125176610 (-4195165427142858109567/1085000000000000000000:ℚ) true)))))
  (.split 0 true
  (.split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3195322623163981509670194237769344785872448844537429351502660015475176022320480613618593195313102428806841441018231611909142491646062457371911909849746855690210396915946111048813927551412208494157938141921328559591644546754510557984313397592203395 (-103779223683170998185107/27125000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2957757287783269712320087539738722296201095928769847978764310018072674413189845632034603779580793875495016523577229989213147500896942562760171650395652604545809879686872385840593262311184403564425390389531848242672577345387674701314809825805549859 (-51927777842745155719591/13562500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1431939612471966366721144516493669730565554017175484163731835309216159375776055625474287788933323946017457958756860273781622190886049214916326344623498620016501714353384141033829842838979100587886098049627265816826846124132332294020676566461563157 (-209056267021345932109661/54250000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 2230298896766161203177720763320131296441547130924353897578799016967641150175543909750809662188708979439928027474984338994891752024665511456775639696073211111011399352255098604352301309317720842314510274467623913971137479049572577355552006281658498 (-13039313129412058781613/3390625000000000000000:ℚ) true)))
  (.split 2 false
  (.split 1 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2841364230694899998221351272580181802616173797527975664425748955883834210299880901092273064511421339218404239880333816030054759989877885162761747614285930009463435864979267516804140155559179976699769623810105876604376115102163101545564058945929505 (-4190308590271395095387/1085000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2425021119397570367544866739729160892445805126487194008972263033130306146092319747346330794981214752274289485060795035305393827873307597621779652064758217824772475161861096335765037774252833112011882112391751927358282344903834292592773526876143906 (-7406637447664024541443/1937500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2433942818521037977410333865904970402491916558378011596375579258864574024714452560763063734198644233131649754627971693700846216015637164854073800797594681853655618887300474970504635762234365870624610941538200370323922768293683337246607174103548182 (-103562214095021416603237/27125000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2086902517073001163656601388982989351394592931878969128880315982750270174771749440575980239382270353155752302421783370260409349398925112234919839520712741921974148030328313532249977365500375642643087207484225557147868441962842551845752865225523478 (-25968017512223053773307/6781250000000000000000:ℚ) true)))))
  (.split 0 true
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 2489372694108067604880818625955494472707108901125916565678520240295202904358793304328927280215402956971504061481534907511664664393718332450577552859332525748623602370119385057618272423284626969570739325482046933599416917491100292221532623160463634 (-209806888608052352294017/54250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2121744507394544036443345750969220832342461907249808499045734119854949049216291098524217392954099492037811209439476105198166438154556302811371944553337658725838987200783507689309798932554142048484904605450626365296083395404092989529690319020560512 (-1295857043921482085989/339062500000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1878087393843837766540672426129300871693653078196793086550593293415764159495830263064352337143776640609544137765004550011594357418088924249371867178525840854694231576428214820959101921335839854228446424797864352827413588008741300401821602929787158 (-163427098252581683887/42382812500000000000:ℚ) true)))))

private theorem cap_checked : ∀ j,ClippedCapPowers.Valid (model.capPower j) (model.caps j) (63/20:ℚ) := by
  decide +kernel

private def supportIndex {n : ℕ} (start : ℕ) (bound : start+n≤692) (j : Fin n) :
    Fin 692 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le bound⟩


private def directSupportCaps : Array ℕ := #[444635244850502614032575, 756923416455649606136955, 812047493897836744477203, 871429254063386608741664, 867708397981340333500860, 295306492954457503766375, 275823074102584224702117, 877198853467767680996778, 858154335860269400322611, 276568833680660342905631, 426385217964886047525863, 274387434231392407463434, 876404290653301099037033, 854728197534741386275994, 864652653963448610506815, 430825514915265608446892, 854136910995170241678296, 887597879469140819889050, 261337425614571449620142, 264969290604201282326326, 435733159262730927850729, 848916464656249486720071, 856462549385486453820446, 834233847211634733968693, 423719266625747068817969, 844223587708787151744804, 872246224884175816973216, 858354223532206255010920, 928237715759226320914221, 780458595537525636169040, 238950752575271901331232, 925159325509847008173133, 225631320590806710343471, 224887290017184196693467, 820609609066334440395387, 491054007977158823149003, 898098313026286819522996, 473592111125275791130217, 476508408081914315123339, 782070667633114137322934, 234822032635354513755415, 923760093230420585521594, 830037948742671234847085, 481281340938676426013440, 803559305162040235496970, 221013239638886397084859, 877704680938355670364395, 844033139625076486486927, 853974436669208227119987, 272610728201758628952377, 438348687913985275476205, 424146748743192920463377, 266559962138336242263161, 265841187529487897219291, 433873082878758793862131, 792376743627937025851239, 833235651072099164671300, 886373278478476270628503, 878105534263573206651278, 302514107461984592206831, 272335540559739892646397, 882380190884544526196002, 869106513641413433528549, 432411934967580873199594, 876075744024659880905155, 273602673021570979340256, 855566767846293157513551, 890275899937120731540263, 274561993613016167409864, 853747872021595517945903, 877502988852336457725781, 264197913945749069821018, 264820906002228590909847, 270784590646769087030346, 826674212833328870891917, 875348736801996805360798, 845892855837601698014546, 443207621158504895010361, 863932021430259365134350, 427506397827876316574927, 870113194193363804433038, 934097493229765152059339, 504800471093323821699173, 925926702879153714708803, 797364441919154913085675, 223586272087109706772999, 225104597687665269899291, 494358353054342436560994, 223941299906487719202418, 448196222912756472120472, 481095378354919388919882, 219078655391021188553310, 822077692331672189198688, 226965719274465247238899, 481353632719721702125662, 924107464873334773300620, 824703020777568198437249, 222589661605551833342157, 827921459036952206037771, 829570690703403216705831, 399510131132262108712496, 715676551003378752984848, 406844801871866038123094, 262927142364922185287048, 249588993465459580682857, 260938388755792885385495, 880963410919123687560309, 403955165563615110855139, 912529647248130320503558, 257322988281007933828195, 905208467245308114317290, 387922260884616407384325, 238365049665721378545587, 912078440526089089964055, 231874407945532842808039, 901548718449581624769167, 248263583629948887450676, 847501630844354046290158, 915777784980032175741263, 547721234032135551834266, 839645156844915674362860, 826002763212278995570284, 270106565734821315140117, 781767088252981960597778, 766664073715915313968225, 413376082601130067169346, 188199563791779452052603, 802434161074979544876858, 830050900471117186613711, 247943161786950143548146, 866139289386109939972550, 803652587910605323292424, 846879397633004421517190, 883202982013202065155319, 150497787047628251388711, 826397436457440092998621, 205658019436725730661341, 385531622864658211940272, 846105512612672804057105, 495210468852850317321812, 425078867444641284735345, 770232396997078266683608, 211047620041523483110308, 997742634406148011398816, 247188755634462412772367, 301379864404389458181853, 857840289866264583482222, 556804597690006994813801, 584068309139747950798072, 1018107334544325613320958, 683060525765855468356855, 728650878314843903753897, 824913086622616462416108, 1098083031363220902531267, 139485908091533695521594, 132185104703032600449847, 427122474778271027738677, 1184715895451512830294106, 1061424271452879194971791, 620956047923718446078273, 197469267083303242216883, 159180365464694053797591, 590686151043826485783598, 615921404929115099806230, 603623029042267716506845, 177112818007978427322674, 1008070988211677204271549, 1020664890131121711405729, 172553805952447842887714, 1011883195092517203415331, 732982876114880156363803, 730695191900899795622501, 180335124350043156095835, 1043751296830536080771483, 144002749183576982552820, 148042658265169690782117, 818245420820220058766808, 559150720688467287698649, 534143331138768431361891, 763280338515577649917753, 549565205392549718620207, 1059772365978800252736742, 718169817698751676172510, 782139216527463611256757, 942266443746528133579550, 493541037829760597565322, 948246341632594512798151, 963766340340334038726052, 721258620032499560480597, 1157594007213656169026, 887607394104713126868221, 885217276646748140965773, 1503567179723101860500575, 131141477609169951081817, 932870872727651775984138, 597060041045984466153827, 641045109492622816167130, 175884973668961008073078, 848592274071198695747983, 163937896581415474426246, 540385519055864583955351, 1007497913620138681034036, 777152399081659813346920, 519274822387962615712614, 1044454492960203066075510, 726506930962664509310345, 823015485402991602786010, 53313255464429345723185, 103514633390100502686300, 803207524300369216511568, 849993055240784199958327, 889511241954067414309152, 706220883985744812990972, 624550373688100164364550, 1472586375802781050443927, 324535139492003921303782, 696122223563104872012908, 786109266740412988302448, 139601780115145016870972, 741314897974663352634485, 145678738539266864229952, 324880762749740808476384, 772902244849743008255153, 223417875496623573627276, 285846030700336012470551, 400738027950082756837303, 341992539435350965577950, 629394963529433339080691, 713335475249767720279595, 141184036581472542298643, 718039729478468839852188, 192084241052100617686683, 198865527609539024103920, 252380311482688640151776, 219810897979732177690763, 907409321909236751986768, 1141313535076103145879480, 271753420080989615859497, 295490975130875228958373, 112154154908724683995038, 1077528117015386254316022, 1077901660256932190707393, 1391205773427207425916097, 944102076731023680355208, 1139361185379972540543875, 1138006505872365253210591, 60924249946968016371170, 1107460748100693229531296, 1039243341245801189089209, 1068705147414139639059132, 85210505717888026278377, 343587851775217851889130, 1252067389686394708133924, 16921270920441186377409, 232947108200097431217806, 1139085078414664180969891, 1136127117551486567405215, 208588687823383337242158, 1179681228295475443150712, 68622288429011618171347, 1062018544781503582987380, 271453876938171395576619, 1054249007112036394151061, 20139993563768116269610, 1218390822982458520105684, 57655915638059935216890, 33780246273725059101394, 857489501328414337272640, 381621182396373615011773, 1116245599165381330770273, 1220312091360604020801227, 39393891101424479871967, 16731939710417712256128, 1091794097614859347173991, 894927145176296594876166, 824310377347869478084236, 641500876001104167586644, 12343559690897168789484, 1381343828631985275823370, 7197909426940567540620, 229601870234645381084130, 835012269515206544501125, 986786344550288299867689, 31735702472800553008544, 881211635341345139327764, 42265784622276038921337, 904061290332604317543394, 162794769633865351737707, 915606358100516472624033, 56043521377852195220761, 266194372920266802581314, 321402577875435784988682, 954074219908809298057376, 13578340751199674621424, 45991378019759663965573, 927913909114204696006367, 884974212531749245705549, 29531856530429513817866, 851206054430138706376975, 151310344382663306977, 230341540951596672225159, 1266308866616297250935462, 233526612283135297438510, 35227019726008960747655, 1252296370205899780140269, 1065529230789361312920491, 709920910779295663233740, 415100491386323218456569, 606653839712385090155034, 679533934992708972343708, 1010512519421869650265101, 338560067687826965453985, 16195111794900975330955, 831787548247284712267927, 147562496967542798178248, 61521841387468680830354, 283195553196363736041682, 601128758944207171014905, 562480029981820712337185, 84999304910979140551759, 690428142134679957652184, 235419947038190229724074, 695886043524747471454528, 125678247805940165769567, 525542356949675423980167, 961298426135854461843896, 406237732654773300694974, 65646867851171297620469, 47674316775957152838439, 479585586500137213335094, 67610112783264816842639, 896236885192370215869773, 1145380497723782428195306, 293594224304272680859148, 133818328059524840308669, 307657164513553822602889, 1094955620580322147115254, 91335044350328287472028, 1084931799911162059645560, 1106078052325576941949102, 677908406071077089872839, 110731453105043282346228, 393520865736862588706404, 1142444586289830483114051, 1101877980633537757003432, 326159194627921074096285, 1061643070487510170851102, 70264791411400586535305, 85082408787592387298058, 1253017627342659685351567, 70732932266467914272838, 1189531034867607364205744, 48807013696853365929194, 1294814007197542896447398, 1179749610275837133653478, 1217356002977819924022133, 273872926095294963420978, 1167657066901582014152466, 1233004765470520889537769, 944984766694109667189917, 163110027946567376161306, 1006674691539745058170811, 42337340236033305414127, 54773472230886923994496, 260102052931304153868098, 774257209065321654403515, 1147958102628483097009, 1103703754234980790603257, 383472795798407234877959, 31856815051440728297587, 1651702230446052073, 421289916967111458621959, 1485561660850758142457577, 409778267664949436279222, 1354457678005178522562516, 2248152319832084448294, 979687504783883721886320, 1341182651669593580007918, 1021653919770506090505942, 1090177823107906066388681, 352518022607321323930, 1211837977313354065359491, 201786488579777165090818, 593878009694591495455319, 1008345387978870361507965, 22011749937689430858081, 883907076012019666754842, 259010594127382566911939, 686247908667531566194363, 412745795897577336064068, 755256241058744069434155, 711063571059594440394638, 63944548188390533538773, 126164300244409974447532, 224441469160047453232822, 64443025631050417706511, 744900945278804815402315, 54441613541833751903042, 399529530961913742885098, 1037517232663467010809901, 238000017617314139111, 1111333428198154372013875, 1501007915136898914077, 413397736889261995819292, 416957201922845757462319, 421536660139584759124609, 458461511247444082081901, 2784911602735760151055, 747573712458570846924671, 1138819455503557888390529, 890906456381013947811317, 431218137339754896048815, 380257891208545668536591, 421998314958890671859656, 12046045361231433848, 908814931352173171908470, 891603006855551380499306, 544956276356179197480253, 949112833215530550209519, 15510336948883089852051, 950663963040955234425866, 539875751364006939815495, 509919999883214721137387, 573720266380108710435945, 13818821041728767190541, 465988719319515404552730, 462700807860995188129940, 362206131627146018751023, 335377106738357939240594, 28206254865787149767527, 456278346537282997107066, 154223835139382972314401, 766265788024823146218915, 118281506860353047611913, 330848183987175162000050, 59212168590800545513257, 1450965098593579962553238, 14562419865260549886, 1396625674258039537118376, 1408036012261142430554650, 126392159575192625211694, 1259845052120901681669642, 22747057235100477822076, 84083993844522295195679, 1351635923682290267496344, 1644973041549354811674, 1718070835534353987, 1436665667615035199757213, 219329738403978389136447, 1285044580210036675315168, 1341627121369777380484158, 1324584401376553990359080, 1341135150847561093659447, 816220296695166322072, 134062060332234285692191, 1361791036477713065286287, 1168126017263421546129865, 3369511850494102344592, 111603222951430927054171, 1458174622816333387062155, 1430484080658367203576948, 1433630403488356402816013, 1356316079587518931124194, 49724197216503566170220, 26083509703575270, 1564557861707095674891368, 1627615082827453313356645, 67462307433335869095050, 60892042065732669370293, 1705503217623811630404011, 1621287526411709323237555, 1560078400102686949832677, 1734182416460393050930, 96940291388105448753815, 1130997716179961381454922, 22735418355330126022284, 1051923419170109580647148, 75572769641222738771399, 1171086845806475629088576, 1257386951218554215095941, 1472627144685028600988393, 77833448110356724142261, 85289806442275892241, 1270090467161970946739781, 1259639972312963003116250, 28718037036160115365661, 14233437197915656872411, 1315985014795413677806149, 92266204399736603603361, 95533116373533053338314, 54599394664802980637920, 1319568150330451760705038, 1136446688685648285492689, 1150347715480605035739284, 1191461742967660178859175, 422680421302268137046, 967461440556424378708648, 130139188446983182971800, 1099570085195445650544949, 1152896734810371124439911, 240897054810240273405, 173035508350110106218373, 1191085872542308328850253, 1267133191452817312724110, 203086590145995308356, 1275842090160218863746823, 1255429939363265229569287, 500178336034362761833, 78692392260031486520963, 1319596916569782108036983, 38684335720941358184, 1228344102482862151837779, 1090690801054716951400326, 1219621098105602688065776, 137591240875356588082590, 227794216605035667379332, 1109667709086801620243903, 84022330348508081775324, 1075026222605911076334206, 1195216880558863666594379, 1048591183250455350739, 1428059252714494454140795, 1640697066805276254400111, 329260335174877878799113, 11568512612145289760758, 1143347576216614006730549, 1107642949265509336024907, 1058402392625121148196271, 279497754336511123804903, 1272052109131391201453589, 4216905063982317476932, 331510533071315227429655, 370231383495845228664518, 1267661156701567209190247, 1351231680396563983092300, 1606203799162097518915527, 3656571541720317775081, 328478996678077034617004, 241412149399425002543232, 892681312550220070173549, 1635485645431795880842457, 1237826322608803340840287, 1243776784434926080123989, 380258233503539303229829, 22123113281111776405292, 11921828831196845447798, 335366783930312922753022, 373545600113626817215312, 1771750302754375070167013, 351972763515382279146319, 1371919415583316546241360, 763347047974743032392538, 110852431956000855948, 1125004519180362472804861, 1537647036501189424868, 1164617352839407764988077, 330259393634835937619818, 183390668106089043978163, 109715454408052095382, 62489613422666195, 1226839337492957113001485, 1275402120648759822881297, 291756714831867237988358, 268458369459587561994574, 916438899890472102133781, 253569291105000608370376, 250786012546059732666261, 265923150748883880969753, 1488136242395104078236917, 23931921474129846955, 1411845823077448564726265, 239313614935749327676923, 808917170955737362335370, 1031151147869311844888291, 317455264759153717440484, 1222267949695614262522664, 91414168256960403157, 212165284849806648101260, 1015349566253520534927242, 1267899574086018373877938, 1200529524653453639136353, 105358106635514401110, 264241705396719051429472, 260305667449152934253848, 248006624846405310808715, 274399339601234154048015, 312156220894534261856157, 1230923579936974942977414, 3861863886310013249892, 1143368690115517924787366, 4728158484913088592439, 1268572195654154970062401, 375710606437124738221770, 4963823694988381177993, 1398181253299186376660928, 3889840970508796651553, 225459550875385705643941, 1270922430054121531968108, 1290213090746962650527896, 308652006783551876942233, 331965538765249708944208, 340066952264947149964, 268856124876131074816, 1233027355438403727486138, 1230692040873181410715774, 1207355490884779637911638, 417556017118652395313064, 1064714168138633501668047, 515436837101790915326926, 1357753430248011020451426, 2983681022830689327239, 445010411229350077076569, 1578812149818120699070667, 1402983443940691715300138, 1554883968090981169138169, 743902389183256270993459, 4315698690064660404004, 1133683623157346408599937, 1671795287887079920371774, 351230335684096645958755, 1518097614183737611, 1652912000933951968085143, 401682990335298335398785, 368739032994561391582659, 1695108765623666149170815, 1072813493511345131407673, 1107669805131365859101391, 1081839049170485866238637, 791430948184277207575428, 784265000662871870831158, 310958589604774343340584, 7767796736107449175688, 330238481332056814093949, 1760317843315029870602523, 225654072155314048140118, 1537607907692036673124171, 345012232944041473799640, 320330381651407497490689, 4227391642549649057101, 815221681370699402197428, 1394897303311157638496212, 384932212540257059664141, 20935440381146182379357, 1353618837829048969338904, 1512019335931838446771893, 457037166751272666238422, 1448761253460741533150335, 1490626716696760519665833, 756419535304036401387682, 48684514714770309428516, 52595728532282273879073, 555906922976454007472795, 1658568377074115465077563, 1393653931026164466368123, 1401744124124965771669107, 633091899760234361960375, 578601172783081758133944, 67095137784775129156794, 1586434997233675018418179, 1514016916933678743698533, 544399559187776570369919, 1354973505101532814285488, 959268468161274709674076, 907705387067876849378915, 1491501856685703938704072, 1139834098327992298780929, 100317347942938518792101, 561071091199999155574450, 540549629076143392080271, 15706887727370321290937, 111462494341330004425899, 1093936388294521953810413, 1043643605267180039088766, 27687597022163904290235, 1112326080462454592939331, 125896802243307919699780, 115181835785740042296663, 1031719105761178438403145, 1201327977028959538078398, 431614922847361318014867, 898078041878440961690568, 319081624172177834927324, 301492329375910322138882, 742267348159791380618106, 27818921572549145389065, 276368874421726102613, 672586527869884095036591, 396729698154765287448187, 848113132920902671371397, 370134142070688355945214, 1211568297719617792516794, 1147011448830604910151699]

private def directSupportCoeff (j : Fin 692) (i : Fin 3) : ℤ :=
  let word := supportWords[j.val/16]! >>> (86*(j.val%16))
  (((word >>> (2+28*i.val)) % (2^28)):ℤ)-100000000

private def directSupportUpper (j : Fin 692) (i : Fin 3) : ℕ :=
  (directSupportCaps[j.val]! >>> (27*i.val)) % (2^27)

private abbrev directSupportValid (j : Fin 692) : Prop :=
  (∀ i : Fin 3, (directSupportCoeff j i).natAbs ≤ 100000000 ∧
    (directSupportCoeff j i).natAbs^127 ≤ (100000000:ℕ)^40 * (directSupportUpper j i)^87) ∧
  directSupportUpper j 0 + directSupportUpper j 1 + directSupportUpper j 2 ≤ 100000000

private theorem supportThrough64 : ∀ j : Fin 64,directSupportValid (supportIndex 0 (by decide) j) := by
  decide +kernel

private theorem supportThrough128 : ∀ j : Fin 64,directSupportValid (supportIndex 64 (by decide) j) := by
  decide +kernel

private theorem supportThrough192 : ∀ j : Fin 64,directSupportValid (supportIndex 128 (by decide) j) := by
  decide +kernel

private theorem supportThrough256 : ∀ j : Fin 64,directSupportValid (supportIndex 192 (by decide) j) := by
  decide +kernel

private theorem supportThrough320 : ∀ j : Fin 64,directSupportValid (supportIndex 256 (by decide) j) := by
  decide +kernel

private theorem supportThrough384 : ∀ j : Fin 64,directSupportValid (supportIndex 320 (by decide) j) := by
  decide +kernel

private theorem supportThrough448 : ∀ j : Fin 64,directSupportValid (supportIndex 384 (by decide) j) := by
  decide +kernel

private theorem supportThrough512 : ∀ j : Fin 64,directSupportValid (supportIndex 448 (by decide) j) := by
  decide +kernel

private theorem supportThrough576 : ∀ j : Fin 64,directSupportValid (supportIndex 512 (by decide) j) := by
  decide +kernel

private theorem supportThrough640 : ∀ j : Fin 64,directSupportValid (supportIndex 576 (by decide) j) := by
  decide +kernel

private theorem supportThrough692 : ∀ j : Fin 52,directSupportValid (supportIndex 640 (by decide) j) := by
  decide +kernel

private theorem support_checked : ∀ j,directSupportValid j := by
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
  by_cases h692 : j.val<692
  · let offset : Fin 52 := ⟨j.val-640,by omega⟩
    have atIndex : supportIndex 640 (by decide) offset=j := by
      apply Fin.ext
      change 640+(j.val-640)=j.val
      omega
    have valid := supportThrough692 offset
    rwa [atIndex] at valid
  omega

private def packedTree0 : ClippedChartTree 692 47 4 :=
  .split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3355653337152037664798863682422601713073536462705601256640959318551598319307880284260813541845833752545545454910011171194154466373368304208165432344021614579461478461693934751119032809368713364498467952130992643217754809655260805622349381610324224 (-104836262833947443840589/27125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3357890351806543317143870167979477933309184819793881539642148529962103267306773679828283220583276521759017178528607242087656985758171585100488259795317325888363462014052691327294025834818461290616022928654400792819846181893632470803285062277480704 (-104906154326399114245293/27125000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3357585029676925586881768940992773413256475029260536097681016686635680625583728729282847839420576756290793384636308902884921930388769647121289729427923798800529612080902038739409377495824226920271022152104673166924025606413875112749836289081426176 (-204876200741229269331/52978515625000000000:ℚ) true))

private theorem packedTree0OK : packedTree0.checkList model ((((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 false false).bisect 2 true false).bisect 1 true false)=true := by
  decide +kernel

private def packedTree1 : ClippedChartTree 692 47 4 :=
  .split 2 false
  (.leaf (decodeClippedLeaf 16 3354752009138618540079254519117429837995416314788815144460153494976319172567023503681698476688736415069327543544321266694590480693165130936260220959197972225538486654055538289347652373808131307157548886613958524718207872628322307727080094733517056 (-104808105876272430704529/27125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3353340083129387726170768548070934330938759955925730378193013377195783318676374559456807566265542586242066246942898593809720984947089822491964410745136348444253641779997702619762640369370434044749789192203051859859193296726082704397124171395842304 (-104763994337650688893869/27125000000000000000000:ℚ) true))

private theorem packedTree1OK : packedTree1.checkList model ((((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 false false).bisect 2 true false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree2 : ClippedChartTree 692 47 4 :=
  .split 1 true packedTree0 packedTree1

private theorem packedTree2OK : packedTree2.checkList model (((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 false false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree0OK,packedTree1OK⟩

private def packedTree3 : ClippedChartTree 692 47 4 :=
  .leaf (decodeClippedLeaf 16 3355997677584860971116641335784589287991421012914266440482868844720238805986224869701490108955348477617193841922159609869542398933142128698986091521649028098482165641114672845401489364901643260191894951725234529131943268108432889104651047032668416 (-26211756084308496734043/6781250000000000000000:ℚ) true)

private theorem packedTree3OK : packedTree3.checkList model (((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 false false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree4 : ClippedChartTree 692 47 4 :=
  .split 2 true packedTree2 packedTree3

private theorem packedTree4OK : packedTree4.checkList model ((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree2OK,packedTree3OK⟩

private def packedTree5 : ClippedChartTree 692 47 4 :=
  .split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3356139529173147560660689868165515172254772942949541887380164141744031976788360340807655245914065861543806173823487808632256012934702197584475683404279642535406192144866760642624432488040588468358046553916806302926371042553846868755768184894181504 (-26212863306266169256749/6781250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3357901525940104613821697466079094832155160551356657265847749931184743192764863409822328648487481317327655701428958137963523674225598013859717791481871635403229121504925343497404767550767609224976632442924544764426949743258188516969470818383925376 (-52453250673021793741833/13562500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3357649365597430416633771616000794654712338493207467669891563090536559139131138335920290734522842435122058479307204901550150049825239682757855456771075819844082264223852461950291541184427050478363732401878390172840647920378020070693488470823686272 (-52449311918423512865991/13562500000000000000000:ℚ) true))

private theorem packedTree5OK : packedTree5.checkList model ((((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 false true).bisect 2 true false).bisect 1 true false)=true := by
  decide +kernel

private def packedTree6 : ClippedChartTree 692 47 4 :=
  .split 2 false
  (.leaf (decodeClippedLeaf 16 3354736589355242338583710569447086264179937364495633736685832370731445683512536824684284993236551488963641934234030195373140166504206120820103044746580127667383775096031886771925779386320104581854779959107746386090312867605774531878904671990087808 (-26201905908665166919593/6781250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3353341698039132786256653241559464108153759709622232131348437293738069795957117176144655853773733224038156000196521516603064210765114140655607162614350545821289405827301297855240948321912274724039506425780835269072521949724102438025849653363445888 (-52382022798736045656669/13562500000000000000000:ℚ) true))

private theorem packedTree6OK : packedTree6.checkList model ((((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 false true).bisect 2 true false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree7 : ClippedChartTree 692 47 4 :=
  .split 1 true packedTree5 packedTree6

private theorem packedTree7OK : packedTree7.checkList model (((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 false true).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree5OK,packedTree6OK⟩

private def packedTree8 : ClippedChartTree 692 47 4 :=
  .leaf (decodeClippedLeaf 16 3337563118183360363617738477072042230267067481683402771726288157117862306531941061378904105019413086796765230882747924086788368584614286254538958746012261009600047034584936420251919987068887700304417183254777797597310221890430032927566920117661824 (-26067773714212800964629/6781250000000000000000:ℚ) true)

private theorem packedTree8OK : packedTree8.checkList model (((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 false true).bisect 2 true true)=true := by
  decide +kernel

private def packedTree9 : ClippedChartTree 692 47 4 :=
  .split 2 true packedTree7 packedTree8

private theorem packedTree9OK : packedTree9.checkList model ((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree7OK,packedTree8OK⟩

private def packedTree10 : ClippedChartTree 692 47 4 :=
  .split 0 false packedTree4 packedTree9

private theorem packedTree10OK : packedTree10.checkList model (((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree4OK,packedTree9OK⟩

private def packedTree11 : ClippedChartTree 692 47 4 :=
  .split 0 false
  (.leaf (decodeClippedLeaf 16 3357223498269392838578155440160950124735006014523281615324168898215442906815321940703602823292153869592198782984783146107331098596024217538188810627141471343073637948514185445202368965254250787186740714650682762506829197716827541529807495335592192 (-26221329306317540913039/6781250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3357397830381108226430857600887560218947840139017813490749261484060084597010068526105065553348212101800052348797156551926553196436246443377028449039927353623035433230442239365846682984242959740173342085290917534966770670078493863424240786554044680 (-104890764447022713840207/27125000000000000000000:ℚ) true))

private theorem packedTree11OK : packedTree11.checkList model (((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 1 false true)=true := by
  decide +kernel

private def packedTree12 : ClippedChartTree 692 47 4 :=
  .split 1 false packedTree10 packedTree11

private theorem packedTree12OK : packedTree12.checkList model ((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 0 true false).bisect 1 true false).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree10OK,packedTree11OK⟩

private def packedTree13 : ClippedChartTree 692 47 4 :=
  .split 0 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3346617109671298815820461081065396794576645248585581719953861013038182777473797565730306887661687116057362982187116183014586801686660297126827963319603038457726247742858736235821701711297205923265804782471660471004668858321737641892381236452999424 (-104553957972316846594491/27125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3342991897762047865692414474949922928531453649575591634585609462621581639864237675912333074611529124439391648441255130061180137974614567844801363696695384960585855900911854352859856074455917286556433105694326541182235731504328871445004195255894272 (-104440697661532890101943/27125000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3346376097415254444438216725082678583423773527975968906471963378331369742095260987716323498782046064123714274150211891655422859411175698387628477297873554924671074839183479692779780737844893310023951368113993585230246978757852485632636579345318016 (-10454642930527987526667/2712500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3342946185397478818375815789136330415329467088586084224911455983223475806174630165957662036813614658955118288689811849334768221010787872586605190428440942478114188032116239049157682549240597222570756037392512716688689695451640136602417185023148296 (-52219637255709565351557/13562500000000000000000:ℚ) true)))

private theorem packedTree13OK : packedTree13.checkList model ((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 0 true false).bisect 1 true false).bisect 2 false true)=true := by
  decide +kernel

private def packedTree14 : ClippedChartTree 692 47 4 :=
  .split 2 false packedTree12 packedTree13

private theorem packedTree14OK : packedTree14.checkList model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 0 true false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree12OK,packedTree13OK⟩

private def packedTree15 : ClippedChartTree 692 47 4 :=
  .split 2 false
  (.leaf (decodeClippedLeaf 16 3353151373111550893385529946231238251841080869042321303849480709448647173052859512024939480841026262980864432445495604200963954630767692301648982368314910531226796313889492309918120781108517057096092192229734532080523343360396971749341599275237644 (-104758098729940560947877/27125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3334943916904739101403637759208393507689563773051640332659653704303085330468642634687663786165938653791624017019276086160853349595270638130779322337388403618845583820364541793810211548560228699997821699585491526295003121274932661606114652623712524 (-208378533878912095731561/54250000000000000000000:ℚ) true))

private theorem packedTree15OK : packedTree15.checkList model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 0 true false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree16 : ClippedChartTree 692 47 4 :=
  .split 1 true packedTree14 packedTree15

private theorem packedTree16OK : packedTree16.checkList model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree14OK,packedTree15OK⟩

private def packedTree17 : ClippedChartTree 692 47 4 :=
  .split 1 true
  (.split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3344007415522630739629922001498997824174949981320472579782751419378563253518360331065699560618764570608431531327450632266197254284042696450838981307517909338241504248302932735885625960449481009642106057671336541034103283632096493653187430507597954 (-104472425205855794578563/27125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3337311140169205129282401987810341244291673913608520220189881999312447232663827733703139938228844016302987479153179436228992493990860921315952384427717811103173736842482930347457738535291492281349090751682379446053472131172716953630242973028040834 (-52131611756008043363721/13562500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3353080134754230714698626287550708764785757867320356842734514105742688907702517343500322472786590539636279877128419767715985045143144676744919081026940230371803516784152370732068367962002456576648810844542477175698626245088283591103531148089942146 (-20951174567498118508641/5425000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3340716489930690435016564174002081755519118844654107958012544360747684003326325232108837522336893267141363703183022459662154870850735920421015487667586793341786166877423629606093606035226519650237105805766296261861483401358793360886290827531370626 (-104369612092847073924051/27125000000000000000000:ℚ) true))

private theorem packedTree17OK : packedTree17.checkList model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 0 true true).bisect 2 true false)=true := by
  decide +kernel

private def packedTree18 : ClippedChartTree 692 47 4 :=
  .leaf (decodeClippedLeaf 16 3346474320393482142075078101160978722485049050663564390932824784924228882210222366214599947332025132414547739355492928409307887612163339685723657409334963139827308363290629764881782992281953174763399253332942560279683692424806167661360829019013389 (-10454949586564378940817/2712500000000000000000:ℚ) true)

private theorem packedTree18OK : packedTree18.checkList model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 0 true true).bisect 2 true true)=true := by
  decide +kernel

private def packedTree19 : ClippedChartTree 692 47 4 :=
  .split 2 true packedTree17 packedTree18

private theorem packedTree19OK : packedTree19.checkList model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 0 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree17OK,packedTree18OK⟩

private def packedTree20 : ClippedChartTree 692 47 4 :=
  .split 0 true packedTree16 packedTree19

private theorem packedTree20OK : packedTree20.checkList model (((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 0 true false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree16OK,packedTree19OK⟩

private def packedTree21 : ClippedChartTree 692 47 4 :=
  .leaf (decodeClippedLeaf 16 3324154783036094108293097750901717313389710044120194919801400397746456768560842918748988462699729864511409096769832516780768205821558450959089460774874944586530576082635208026041605768365605986058046175034272479037787139696642091097037071926509839 (-103852198284090771613359/27125000000000000000000:ℚ) true)

private theorem packedTree21OK : packedTree21.checkList model (((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 0 true false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree22 : ClippedChartTree 692 47 4 :=
  .split 1 true packedTree20 packedTree21

private theorem packedTree22OK : packedTree22.checkList model ((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree20OK,packedTree21OK⟩

private def packedTree23 : ClippedChartTree 692 47 4 :=
  .leaf (decodeClippedLeaf 16 3345122536748804037727840823551264927537918478120686158037994163532887309072682950390649271813320900012459769858779575531316139106856414051959553699922859990545389774541815630610176108039624360934076807979840199027050904234249017788368829033787522 (-104507265117872584300377/27125000000000000000000:ℚ) true)

private theorem packedTree23OK : packedTree23.checkList model ((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 0 true true)=true := by
  decide +kernel

private def packedTree24 : ClippedChartTree 692 47 4 :=
  .split 0 true packedTree22 packedTree23

private theorem packedTree24OK : packedTree24.checkList model (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree22OK,packedTree23OK⟩

private def packedTree25 : ClippedChartTree 692 47 4 :=
  .leaf (decodeClippedLeaf 16 3356591860183465236622859497139636142588059505817895414450532222106152179461015192407951621038669304599343302465323975686158429881149454220165356951875757162176516330837799488896720230790771485014134182632001404234827665629334205256020954687291665 (-655409899585208726061/169531250000000000000:ℚ) true)

private theorem packedTree25OK : packedTree25.checkList model (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 2 false true)=true := by
  decide +kernel

private def packedTree26 : ClippedChartTree 692 47 4 :=
  .split 2 false packedTree24 packedTree25

private theorem packedTree26OK : packedTree26.checkList model ((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree24OK,packedTree25OK⟩

private def packedTree27 : ClippedChartTree 692 47 4 :=
  .leaf (decodeClippedLeaf 16 3325723355290634829094972804301346014223748891065272687686728189131471253886755738136229625308714880130254264196634808075580071723258066567061445164659193948794317711490976124510812365847407028236955280220939474033617121658307859947821632567197969 (-51950600899988957630409/13562500000000000000000:ℚ) true)

private theorem packedTree27OK : packedTree27.checkList model ((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree28 : ClippedChartTree 692 47 4 :=
  .split 2 true packedTree26 packedTree27

private theorem packedTree28OK : packedTree28.checkList model (((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree26OK,packedTree27OK⟩

private def packedTree29 : ClippedChartTree 692 47 4 :=
  .split 2 true
  (.split 1 false
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3357199561139455617633379000498594781338222220570673547338320467284092772919043304333258687193393287957024361762621336939595908472287102545956649562593579660501892606787774989789534861629430525156070688207458387388519767623479566845860857363382540 (-104884570433229787714719/27125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3355449572007864459521888154231379219400092279719871234600709730919470803640960127740649265032622898041307913895669100035597567134471876421832281708530187112143382002709897088664361400849148938489165010050978897344798905930050921512964802482118785 (-104829898275404091020709/27125000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3316841039127411317615546331247817239646636169526347990786097731166702156121124293382993995012116391505620943300329363735578572757106124828428720450002418913165436965700862763979306096446219206250088541541394236708129498794733618214749162430611727 (-417369944015725381958863/108500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3347677428153852561307830124715262418961475532227964019804688387684527999653813863817117750202636768612199452341332565206168116828651527147548217361959773142057942059403250482754393087007155070037049582863965227911735025039803641967485517564297487 (-52293542560579679679951/13562500000000000000000:ℚ) true))

private theorem packedTree29OK : packedTree29.checkList model ((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false true).bisect 2 false false).bisect 1 true false).bisect 0 true false)=true := by
  decide +kernel

private def packedTree30 : ClippedChartTree 692 47 4 :=
  .leaf (decodeClippedLeaf 16 3331503768442931886540694807004417291303523307099740038855411505945425572424069612085471051645489716458788157548084905845859226123257673694367631178831238975540917526990604248500279604682641280123195467823143758732749693058377146391747964877123714 (-26020447585015271718957/6781250000000000000000:ℚ) true)

private theorem packedTree30OK : packedTree30.checkList model ((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false true).bisect 2 false false).bisect 1 true false).bisect 0 true true)=true := by
  decide +kernel

private def packedTree31 : ClippedChartTree 692 47 4 :=
  .split 0 true packedTree29 packedTree30

private theorem packedTree31OK : packedTree31.checkList model (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false true).bisect 2 false false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree29OK,packedTree30OK⟩

private def packedTree32 : ClippedChartTree 692 47 4 :=
  .leaf (decodeClippedLeaf 16 3296242761136304396342320434835058099534207770872613539031473582498419498966812018446300269094441881040682929091669935577108886712202540988118518559404821534761005448556335212375946462866342808850035545130174064725752776023586534569795887692697873 (-25925305306332290697569/6781250000000000000000:ℚ) true)

private theorem packedTree32OK : packedTree32.checkList model (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false true).bisect 2 false false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree33 : ClippedChartTree 692 47 4 :=
  .split 1 true packedTree31 packedTree32

private theorem packedTree33OK : packedTree33.checkList model ((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false true).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree31OK,packedTree32OK⟩

private def packedTree34 : ClippedChartTree 692 47 4 :=
  .split 1 true
  (.split 0 true
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 3355808889426229667940170799267348977597075178762286478042095397961242317120344140992363076766077054683580382040281775626595828442779371634150448021903770750701516410993843502986230233631482256164358909115597103801928505120438377590264457754657039 (-10484112409006887981249/2712500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3342032302763134936352626213951580824634305543522397837936269024738606587711327329841498337648075930636999976669609483456279092706493379262095547770696707392360387143138402553533333973931265897177357150068104848036995812308278543570155641615237391 (-104410720546543552230189/27125000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3225433344682219515664617555920892297483820467676068548044833376972972212409991296265403194689160433120999246695764868165933036433142753420472637708215381054144443172205622336318888543246480685472622728854588717219536069771400665005163690026442882 (-26063645723814582891613/6781250000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3018792306721351382061416580627018575522668603241596172726589109367222247448546966670832547787511553994407696170020888940810364508155845841504568338945478648913769490217999016000605204270737949825349232614583236797174244099098979841526724458529041 (-20838852373724745480669/5425000000000000000000:ℚ) true))

private theorem packedTree34OK : packedTree34.checkList model (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false true).bisect 2 false true).bisect 2 true false)=true := by
  decide +kernel

private def packedTree35 : ClippedChartTree 692 47 4 :=
  .split 1 true
  (.leaf (decodeClippedLeaf 16 3070824568485514859332453865495897562440779385229832623331447935567156124945516480569687461983808579388644213912809844767621897025883197116522685264975212264689605822379429957048086044158041599819873983820337520515538936587762320300565704086995217 (-104521104003178703592093/27125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2557818742243529990789126191338616757571985089510004129327344705664044582409522884990216726734321778472853882398365075737879146176850283779530071752204511617818271233113837989426750229216533878953733299196740480610443335451108352901081642560168066 (-104717750017954045088801/27125000000000000000000:ℚ) true))

private theorem packedTree35OK : packedTree35.checkList model (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false true).bisect 2 false true).bisect 2 true true)=true := by
  decide +kernel

private def packedTree36 : ClippedChartTree 692 47 4 :=
  .split 2 true packedTree34 packedTree35

private theorem packedTree36OK : packedTree36.checkList model ((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false true).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree34OK,packedTree35OK⟩

private def packedTree37 : ClippedChartTree 692 47 4 :=
  .split 2 false packedTree33 packedTree36

private theorem packedTree37OK : packedTree37.checkList model (((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree33OK,packedTree36OK⟩

private def packedTree38 : ClippedChartTree 692 47 4 :=
  .split 1 false packedTree28 packedTree37

private theorem packedTree38OK : packedTree38.checkList model ((tailRatioRanges (1:ℚ)).bisect 0 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree28OK,packedTree37OK⟩

private def packedTree39 : ClippedChartTree 692 47 4 :=
  .split 2 true
  (.split 0 false
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 3357275592132149370900626757783170186044312942259436942107936405123915272699065482792664429572510512879674082449911043119248420443528263360299842602421945860696551904960873608425297419967966933828478660816838800569098650496299134118741670652203136 (-104886944431071287674527/27125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3346430952252737454427584250478252263298195924618984838411321401413211241341555379764329289313258991137843095597174626780749343972300955222588891431128558579218738469311083222145164125125226031454006474698110189150900354221319814930561368109326464 (-104548141252527794442063/27125000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3333800717086539198175821502332459235198739673496973997295669805783799610342659466519830969309362828757984862690817923095666077351920847002690934239703387689536347338863788316491361346155382009131054097042858774092475471093035428601901914438434945 (-416614206073571045973/108500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3344853419853802515924407432492131715128926265148798219907247905382956761381421965043800776688699140143526721149349150006148844633448835526211502923432892010206690823925859934727391534680907802082801219016750148161120141898207653213273067702534418 (-104498859909738976578969/27125000000000000000000:ℚ) true))

private theorem packedTree39OK : packedTree39.checkList model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false)=true := by
  decide +kernel

private def packedTree40 : ClippedChartTree 692 47 4 :=
  .leaf (decodeClippedLeaf 16 3296872575937034659112946663180333488079161215893328281705656552953234587809176015197160173306742160435160158101241254125040816057815934123023698347857111131526932199067551715334651481428574216722008077266074548833524041955412496845154356402929938 (-2574996376455795366717/678125000000000000000:ℚ) true)

private theorem packedTree40OK : packedTree40.checkList model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree41 : ClippedChartTree 692 47 4 :=
  .split 1 true packedTree39 packedTree40

private theorem packedTree41OK : packedTree41.checkList model (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 false false).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree39OK,packedTree40OK⟩

private def packedTree42 : ClippedChartTree 692 47 4 :=
  .leaf (decodeClippedLeaf 16 3338160843164632646231873243318214300517117908812606393849282956575285984430120169414114931408199629464889011417540326483123623481558664520046319615458625670118493814834563120308451376387500806543104958802996844512286146331026085923163427345613078 (-26072442241292784057543/6781250000000000000000:ℚ) true)

private theorem packedTree42OK : packedTree42.checkList model (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 false false).bisect 0 true true)=true := by
  decide +kernel

private def packedTree43 : ClippedChartTree 692 47 4 :=
  .split 0 true packedTree41 packedTree42

private theorem packedTree43OK : packedTree43.checkList model ((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree41OK,packedTree42OK⟩

private def packedTree44 : ClippedChartTree 692 47 4 :=
  .split 2 true
  (.leaf (decodeClippedLeaf 16 3353850941594512533417619174940333677398237817870476825488085665922769254368052166164823022947581456366557535704984241638217414210986238006258358371881652516402380430377563582744900336366607513244942790036312962630335370136757062485362111018254617 (-523899774095684577819/135625000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2957124920383264132968497150423144401512706465158331709489203677190664581991902049000025814245241288924073888737221193413272993739511851946331910550976355014595219520535579003065343877133290357807740190132933281408451518501580538162527174801047833 (-104220751514524183196477/27125000000000000000000:ℚ) true))

private theorem packedTree44OK : packedTree44.checkList model (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 false true).bisect 0 true false)=true := by
  decide +kernel

private def packedTree45 : ClippedChartTree 692 47 4 :=
  .leaf (decodeClippedLeaf 16 3345868546910414309416380491372738164183264244805997017052513596674057677426211246699981901270561453809089363962206636905738238828163185144858811915953161802686461341945994119334937175221605694260979556097508755744756656346973435266745279827230848 (-104530571476276567293513/27125000000000000000000:ℚ) true)

private theorem packedTree45OK : packedTree45.checkList model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 0 false false)=true := by
  decide +kernel

private def packedTree46 : ClippedChartTree 692 47 4 :=
  .split 1 true
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 2583925815986519990393530532486861831602167596342572756738216018644334572774104731411406885401221710748319378216842967952143475002927404504909528606605229939490631203905097757876256352444564555212550917389201563788671744302090334271331621095014684 (-83809727830661776300019/21700000000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3119000686246826444388164639913462346920142730955506379821907652797038456483801223500324924827146153590041499377875953057564639387957635275591302128154359543835659830143333705002524670363393237200623798932746258291909352084029627476485033511075969 (-103916565415313593295329/27125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2365580224753712284395456802229436845676399500347202477016647816981185419306791924480909932337148055118544994334481548835961795491799490312264919125496384123695418266765002779198611927229202493263736465046043952659548742960500571950721781159162140 (-209176933939290484511349/54250000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 1808788829644359170368409430865478128784327762765734901269737211303399705772713848106988973182330831203055887301518479899621183714266365809334216882724708725465691431584871231336793895877567208800300898193017554020696378841818614853128471097032992 (-51315542748458665831179/13562500000000000000000:ℚ) true))

private theorem packedTree46OK : packedTree46.checkList model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 0 false true)=true := by
  decide +kernel

private def packedTree47 : ClippedChartTree 692 47 4 :=
  .split 0 false packedTree45 packedTree46

private theorem packedTree47OK : packedTree47.checkList model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 false true).bisect 0 true true).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree45OK,packedTree46OK⟩

private def packedTree48 : ClippedChartTree 692 47 4 :=
  .split 2 true
  (.leaf (decodeClippedLeaf 16 2748277446865328275684462617091122044789610901102849821815438859050145485130404800402343221434083443891603562018113550642174692366304333329610887319637463598214801467933603450394233980287324317015338002111866972060949593221073800865700363878351126 (-10489953026885894205957/2712500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2295102906674701838365191242101672027169534633213063676924569507725642919100477824053035623084957256067637415808442499495794447627256339512268716004035298945055399698009978904200727290293280120519629597936703508772398987045694662023550720887046422 (-412995030301678923544893/108500000000000000000000:ℚ) true))

private theorem packedTree48OK : packedTree48.checkList model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 false true).bisect 0 true true).bisect 2 true true)=true := by
  decide +kernel

private def packedTree49 : ClippedChartTree 692 47 4 :=
  .split 2 true packedTree47 packedTree48

private theorem packedTree49OK : packedTree49.checkList model (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 false true).bisect 0 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree47OK,packedTree48OK⟩

private def packedTree50 : ClippedChartTree 692 47 4 :=
  .split 0 true packedTree44 packedTree49

private theorem packedTree50OK : packedTree50.checkList model ((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree44OK,packedTree49OK⟩

private def packedTree51 : ClippedChartTree 692 47 4 :=
  .split 2 false packedTree43 packedTree50

private theorem packedTree51OK : packedTree51.checkList model (((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree43OK,packedTree50OK⟩

private def packedTree52 : ClippedChartTree 692 47 4 :=
  .split 0 false
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 3352622359935254286127387159310181649258060932997896794115940260202290098209042249614847573520922983878633624553844985237598314819227099515472653715930213810940700755980503445495341666633812341269931492764767740730117751268531831951816496957964564 (-10474157069139499521159/2712500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3339662032007697415910896728370294339515375092623468764387490078498241412646739692137149345391500197897984761445732533647864463240365530148851686692734198081064037404595013355616456649909288598690394981944524890274823354667296012608838573102547235 (-208673338406673290836139/54250000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3325829913286904237149427779909664659076260142825341544000652716431242405985611950150229265696104176820231214794498318683531966314525775829649852518127279982664407226832601734552922759035863467889271405411301334595290431948261848167293641531494529 (-2976009004806436242511/775000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2615972006834695114213114439877219242369381000413568781086417213439067170685009264309558037253768953398595272783684086026337574873627845491014762510262644203507148404468543388750132979460944978882069951428273402594702648947174276948291051727307029 (-418533096697560768997231/108500000000000000000000:ℚ) true)))

private theorem packedTree52OK : packedTree52.checkList model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false false)=true := by
  decide +kernel

private def packedTree53 : ClippedChartTree 692 47 4 :=
  .split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3056041424206231872918820100813232827216178019882152909926229942065833207062500168657884991422304123809222314362034070971030733363161251716908866720711413367967692202806918756934372644167579011994767650101467734398536307431214561132527250164760869 (-104760983223463201571847/27125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2628459452723077179668952886689325719958662567831568267672702564719189602628816476199374534994959862131782444036454584585976230983946765020222750871568364340977305588487436847672311914676281827208046593546517910630594465645021393045295611268391041 (-8386943134043231374609/2170000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2938493498274405361901023637388653450240716274406046560900700936756260932545084559397765089599188616697380640368686755303291019140157933262093490785233009126940525137115648819672445709562688280288321880116212305916797746461037744081426727020347671 (-52302771508563302761533/13562500000000000000000:ℚ) true))

private theorem packedTree53OK : packedTree53.checkList model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false true).bisect 0 true false)=true := by
  decide +kernel

private def packedTree54 : ClippedChartTree 692 47 4 :=
  .split 0 false
  (.leaf (decodeClippedLeaf 16 2984076670063924989158585247751338354197971570745876661606920946987970046454148538351184929674753139313639906699771058538036312707166364917577959207538606653046252287320130270487681546788674398317166373506983780473395072862038684633903202904129831 (-41945078575343232701921/10850000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2588418546992260786127187008126407678550245538358849458988237071198803665785489293521093717715792405249041926115332640923679471931222913512598678619290623047682459835288299199913833814552106709729773424420162002211721628293021142588881526625271939 (-208276758187021765858947/54250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1312140554448826937692899547110789778670866456146610136551001549687999292257711498700209727603015704741818517010495257382430063344882065449305338763946699658398660144096465889672058675833603192783586014228052688020887385667088822813608195488805160 (-2597073529305052079517/678125000000000000000:ℚ) true)))

private theorem packedTree54OK : packedTree54.checkList model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false true).bisect 0 true true).bisect 1 true false)=true := by
  decide +kernel

private def packedTree55 : ClippedChartTree 692 47 4 :=
  .split 0 false
  (.leaf (decodeClippedLeaf 16 2852750490465395876848683194269868577836910586838502405573513832991609036325838723416606470786585172836064396355935975560461890229207917913689595888354871148183416437210868527642119300897628613836374619262936003002990659421150622112316033163600000 (-26048613551719140002907/6781250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2399022895780811122487264167293998360115102643534885106796149834575030889678102572010622955120142574976559030783903450604727397298105649394650597507944902778178076362297982063850433165159316727803887990648103446805070065644970400349559419947618433 (-208209273165087110629073/54250000000000000000000:ℚ) true))

private theorem packedTree55OK : packedTree55.checkList model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false true).bisect 0 true true).bisect 1 true true)=true := by
  decide +kernel

private def packedTree56 : ClippedChartTree 692 47 4 :=
  .split 1 true packedTree54 packedTree55

private theorem packedTree56OK : packedTree56.checkList model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false true).bisect 0 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree54OK,packedTree55OK⟩

private def packedTree57 : ClippedChartTree 692 47 4 :=
  .split 0 true packedTree53 packedTree56

private theorem packedTree57OK : packedTree57.checkList model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree53OK,packedTree56OK⟩

private def packedTree58 : ClippedChartTree 692 47 4 :=
  .split 2 false packedTree52 packedTree57

private theorem packedTree58OK : packedTree58.checkList model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 1 true false).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree52OK,packedTree57OK⟩

private def packedTree59 : ClippedChartTree 692 47 4 :=
  .leaf (decodeClippedLeaf 16 3238672478963250789318531859506027436874597056386702044045025965914257815045370861212208062999706179023724572135434198386796021598162760265223486084034458718318948701164328790695381606709384985511198824680253384527902924917267829567680472883413122 (-52416506790140425269683/13562500000000000000000:ℚ) true)

private theorem packedTree59OK : packedTree59.checkList model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 1 true false).bisect 0 true true).bisect 2 false false).bisect 0 false false)=true := by
  decide +kernel

private def packedTree60 : ClippedChartTree 692 47 4 :=
  .split 1 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3297995276820239810036547849978631177543047870003636135676587598228885963431027919344759652316479455725585592044002084898834030329523911186773830759613548120673476731149286461951662473822156996302585856103613465751176241924619984817897074614808705 (-6510044750965771896943/1695312500000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1311955673329902783514734258339263757103998265364597923705799452622168927557721852551480424163935282931834354085756815863376331615357982639735666175133142283871748089029456838980539427459452459996362323148264285027720529728734393811441768357024028 (-29965329410660675968231/7750000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3035847602965569482176496472428222690597783550535861028368817547175710920268011701039668871148543347231907479653248456606273314622256065439943583087527492712798335682122083080228004157429794918988139603954497721952026651370829556515948241362100353 (-104435303708431202882171/27125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1766181129060854738856605087535994240327303118696021680762429103314919828858650073816931763999178671728475846691946412609361612516614057063501559166312910593472712164329165898901053120030972609239123361971365039064541477285936955309754706011377948 (-417815675060408476505187/108500000000000000000000:ℚ) true)))

private theorem packedTree60OK : packedTree60.checkList model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 1 true false).bisect 0 true true).bisect 2 false false).bisect 0 false true)=true := by
  decide +kernel

private def packedTree61 : ClippedChartTree 692 47 4 :=
  .split 0 false packedTree59 packedTree60

private theorem packedTree61OK : packedTree61.checkList model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 1 true false).bisect 0 true true).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree59OK,packedTree60OK⟩

private def packedTree62 : ClippedChartTree 692 47 4 :=
  .split 0 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2495847752873296537064584112893314936022225571326564163102723310793600398008119298654494886904322792271767583411082875019349046591322704163034779736574431185991156468892156724374351259829037765928503363253115607520737248228792493065226896930664747 (-208321747273293863598103/54250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1629179453349621070171210320436535229169403027886831190516455300328615267400797469101455868524684798310546413356671072123961708263083987393773017905219713738917640056827052509694541847181437399513696556703360290100592356545204413006753854182433067 (-1860929562539907127687/484375000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1883444726689754899394210345210846016187287232863522635893489520791560619559350502254347362627862636465096965671362535686785532348871945659752094406911678337594215179847904370136601579285157176451556596946542610382847883848642631154962782354207020 (-417875899786662000969423/108500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 956141463047039655372807865277879937453229810741539418964002776174910688308746412172267404302212158591445680284582734453273372103872890896006567220394195823905301542460012641947207078207853930571604629181735948223325567045975875845157480888807724 (-207690319700719310509389/54250000000000000000000:ℚ) true)))

private theorem packedTree62OK : packedTree62.checkList model ((((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 1 true false).bisect 0 true true).bisect 2 false true).bisect 0 true false).bisect 1 true false).bisect 2 true false)=true := by
  decide +kernel

private def packedTree63 : ClippedChartTree 692 47 4 :=
  .split 0 false
  (.leaf (decodeClippedLeaf 16 2540435645367914270124591906593800710882355851664271430750884535358974277822706576948985133124816098091663058307234025152300773003548000723144443675136224390120760175640694778834593654702729142926030494168975425266009719757930262431990766264205611 (-262037099250684556017/67812500000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1992166389454684314782684467619103417512450075047946644898368421885196413308997557400004757015004862335470782953005330722249254270849891543431210268652389298636189081755871179729817593624306069686519541388041705444757921933765780067222698682581292 (-104646256947018076119731/27125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1342624502446786493174146891078772573439916239013227251432564398549284207000498552477941185411217228917173197162977890973528741390619852624170234491403618196086190808378289886416010718063640337012388473074952498175821295005634895986361127823704364 (-207659816660053328917189/54250000000000000000000:ℚ) true)))

private theorem packedTree63OK : packedTree63.checkList model ((((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 1 true false).bisect 0 true true).bisect 2 false true).bisect 0 true false).bisect 1 true false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree64 : ClippedChartTree 692 47 4 :=
  .split 2 true packedTree62 packedTree63

private theorem packedTree64OK : packedTree64.checkList model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 1 true false).bisect 0 true true).bisect 2 false true).bisect 0 true false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree62OK,packedTree63OK⟩

private def packedTree65 : ClippedChartTree 692 47 4 :=
  .split 2 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2560850995759950999819248526824440839226164492572567337419272646535684969704199786390607234053109967661338368402486514264928278556994007722207719664702140824219234515363010720369309570712374655092689106300704560049501394290694307382245540380361003 (-52267154482637582880971/13562500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2210844469766538221766452032922540970432883174681717578510340938322532179802594209813940602542384973999792966922238637759769407695349157506073343875958857507067203165131647665317656160904404735230104800033240577836597651326078648512960551503348013 (-104841145817661699215751/27125000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2300523715892388128288232739449021666759790213442357618019511723717720560647716939012548191484372854765858889341334293942423778514987197506661738444180338883754174469948497167685288452922112956391338762368107952162161255653619658434837893335040289 (-12997404001264487894933/3390625000000000000000:ℚ) true))

private theorem packedTree65OK : packedTree65.checkList model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 1 true false).bisect 0 true true).bisect 2 false true).bisect 0 true false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree66 : ClippedChartTree 692 47 4 :=
  .split 1 true packedTree64 packedTree65

private theorem packedTree66OK : packedTree66.checkList model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 1 true false).bisect 0 true true).bisect 2 false true).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree64OK,packedTree65OK⟩

private def packedTree67 : ClippedChartTree 692 47 4 :=
  .leaf (decodeClippedLeaf 16 830120965229503491254764198175030490989012760099290713874662427858473502486421929878816912599218094409231844731421129075636850304056864264616163319139880301696655970680641107533642050369653248201048823406313262918629695327845852444985783125176610 (-4195165427142858109567/1085000000000000000000:ℚ) true)

private theorem packedTree67OK : packedTree67.checkList model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 1 true false).bisect 0 true true).bisect 2 false true).bisect 0 true true)=true := by
  decide +kernel

private def packedTree68 : ClippedChartTree 692 47 4 :=
  .split 0 true packedTree66 packedTree67

private theorem packedTree68OK : packedTree68.checkList model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 1 true false).bisect 0 true true).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree66OK,packedTree67OK⟩

private def packedTree69 : ClippedChartTree 692 47 4 :=
  .split 2 false packedTree61 packedTree68

private theorem packedTree69OK : packedTree69.checkList model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 1 true false).bisect 0 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree61OK,packedTree68OK⟩

private def packedTree70 : ClippedChartTree 692 47 4 :=
  .split 0 true packedTree58 packedTree69

private theorem packedTree70OK : packedTree70.checkList model (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree58OK,packedTree69OK⟩

private def packedTree71 : ClippedChartTree 692 47 4 :=
  .split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3195322623163981509670194237769344785872448844537429351502660015475176022320480613618593195313102428806841441018231611909142491646062457371911909849746855690210396915946111048813927551412208494157938141921328559591644546754510557984313397592203395 (-103779223683170998185107/27125000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2957757287783269712320087539738722296201095928769847978764310018072674413189845632034603779580793875495016523577229989213147500896942562760171650395652604545809879686872385840593262311184403564425390389531848242672577345387674701314809825805549859 (-51927777842745155719591/13562500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1431939612471966366721144516493669730565554017175484163731835309216159375776055625474287788933323946017457958756860273781622190886049214916326344623498620016501714353384141033829842838979100587886098049627265816826846124132332294020676566461563157 (-209056267021345932109661/54250000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 2230298896766161203177720763320131296441547130924353897578799016967641150175543909750809662188708979439928027474984338994891752024665511456775639696073211111011399352255098604352301309317720842314510274467623913971137479049572577355552006281658498 (-13039313129412058781613/3390625000000000000000:ℚ) true))

private theorem packedTree71OK : packedTree71.checkList model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 1 true true).bisect 0 true false)=true := by
  decide +kernel

private def packedTree72 : ClippedChartTree 692 47 4 :=
  .split 2 false
  (.split 1 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2841364230694899998221351272580181802616173797527975664425748955883834210299880901092273064511421339218404239880333816030054759989877885162761747614285930009463435864979267516804140155559179976699769623810105876604376115102163101545564058945929505 (-4190308590271395095387/1085000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2425021119397570367544866739729160892445805126487194008972263033130306146092319747346330794981214752274289485060795035305393827873307597621779652064758217824772475161861096335765037774252833112011882112391751927358282344903834292592773526876143906 (-7406637447664024541443/1937500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2433942818521037977410333865904970402491916558378011596375579258864574024714452560763063734198644233131649754627971693700846216015637164854073800797594681853655618887300474970504635762234365870624610941538200370323922768293683337246607174103548182 (-103562214095021416603237/27125000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2086902517073001163656601388982989351394592931878969128880315982750270174771749440575980239382270353155752302421783370260409349398925112234919839520712741921974148030328313532249977365500375642643087207484225557147868441962842551845752865225523478 (-25968017512223053773307/6781250000000000000000:ℚ) true))

private theorem packedTree72OK : packedTree72.checkList model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 1 true true).bisect 0 true true)=true := by
  decide +kernel

private def packedTree73 : ClippedChartTree 692 47 4 :=
  .split 0 true packedTree71 packedTree72

private theorem packedTree73OK : packedTree73.checkList model (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 1 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree71OK,packedTree72OK⟩

private def packedTree74 : ClippedChartTree 692 47 4 :=
  .split 1 true packedTree70 packedTree73

private theorem packedTree74OK : packedTree74.checkList model ((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree70OK,packedTree73OK⟩

private def packedTree75 : ClippedChartTree 692 47 4 :=
  .split 0 true
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 2489372694108067604880818625955494472707108901125916565678520240295202904358793304328927280215402956971504061481534907511664664393718332450577552859332525748623602370119385057618272423284626969570739325482046933599416917491100292221532623160463634 (-209806888608052352294017/54250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2121744507394544036443345750969220832342461907249808499045734119854949049216291098524217392954099492037811209439476105198166438154556302811371944553337658725838987200783507689309798932554142048484904605450626365296083395404092989529690319020560512 (-1295857043921482085989/339062500000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1878087393843837766540672426129300871693653078196793086550593293415764159495830263064352337143776640609544137765004550011594357418088924249371867178525840854694231576428214820959101921335839854228446424797864352827413588008741300401821602929787158 (-163427098252581683887/42382812500000000000:ℚ) true))

private theorem packedTree75OK : packedTree75.checkList model ((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 2 true true)=true := by
  decide +kernel

private def packedTree76 : ClippedChartTree 692 47 4 :=
  .split 2 true packedTree74 packedTree75

private theorem packedTree76OK : packedTree76.checkList model (((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree74OK,packedTree75OK⟩

private def packedTree77 : ClippedChartTree 692 47 4 :=
  .split 1 false packedTree51 packedTree76

private theorem packedTree77OK : packedTree77.checkList model ((tailRatioRanges (1:ℚ)).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree51OK,packedTree76OK⟩

private def packedTree78 : ClippedChartTree 692 47 4 :=
  .split 0 false packedTree38 packedTree77

private theorem packedTree78OK : packedTree78.checkList model (tailRatioRanges (1:ℚ))=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree38OK,packedTree77OK⟩

private theorem tree_checked : tree.check model (tailRatioRanges (1:ℚ))=true := by
  rw [show tree=packedTree78 from rfl]
  apply ClippedChartTree.check_of_checkList
  exact packedTree78OK

private theorem numeric310Positive0TailsG0S2Grouped4Support16Direct (p : ℝ) (hL : (63/20 : ℝ)≤p) (hU : p≤(127/40 : ℝ)) (X : Matrix3)
    (chart : ChartFacts model.core.parameters p X model.core.orders model.core.signs)
    (mainPos : ∀ i,0<signedPair X model.core.signs i (model.core.orders i 0))
    (bank : ∀ j,(model.bank j).eval (chartPoint p X)≤(model.bank j).bound)
    (ranges : (tailRatioRanges (1:ℚ)).Contains X model.core.orders model.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(63/20 : ℝ) by norm_num).trans_le hL
  have hCore : ClippedRowsHold model p (63/20:ℚ) X := by
    refine ⟨chart, by norm_num, by simpa using hL, cap_checked, mainPos, bank, ?_, ?_⟩
    · simp only [model,asRow,Row.eval]
      simp
    · intro j
      apply lpSupportRow_of_norm_support
      intro x
      have h := support_checked j
      have power (i : Fin 3) :
          (directSupportCoeff j i).natAbs^127 * (100000000:ℕ)^87 ≤
            (directSupportUpper j i)^87 * (100000000:ℕ)^127 := by
        have H := Nat.mul_le_mul_right ((100000000:ℕ)^87) (h.1 i).2
        convert H using 1
        rw [show (127:ℕ)=40+87 from rfl, pow_add]
        ac_rfl
      have bound := integer_support_interval (b := (127/40:ℝ)) (m := 127) (n := 87) (D := 100000000)
        (by norm_num) (by norm_num) pPositive (by norm_num) hU (by norm_num)
        (directSupportCoeff j) (directSupportUpper j) (fun i => (h.1 i).1) power h.2 x
      change (∑ i : Fin 3, (((directSupportCoeff j i : ℚ)/100000000 : ℚ) : ℝ)*x i) ≤ lpNorm p x
      norm_num only [Nat.cast_ofNat] at bound
      simpa only [Rat.cast_div, Rat.cast_intCast, Rat.cast_ofNat] using bound
  exact tree.sound_of_rows hCore ranges tree_checked




private theorem physical310Positive0TailsG0S2Grouped4Support16Direct (p K : ℝ) (hL : (63/20 : ℝ)≤p) (hU : p≤(127/40 : ℝ)) (X : Matrix3)
    (ordered : OrderedChart p (model.core.parameters.k:ℝ) (model.core.parameters.A:ℝ)
      (model.core.parameters.d:ℝ) X model.core.orders model.core.signs)
    (failure : tripleDeficit p K X<0) (cut : SmallRowCutAt p K)
    (hEscape : (1/4 : ℝ)*pair X 0 0≤pair X 0 1) : False := by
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
  apply numeric310Positive0TailsG0S2Grouped4Support16Direct p hL hU X chart mainPos ?_ (RatioRanges.start_contains chart)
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

theorem solution (p K : ℝ) (hL : (63/20 : ℝ)≤p) (hU : p≤(127/40 : ℝ)) (X : Matrix3)
    (ordered : OrderedChart p ((74512619/65100000:ℚ):ℝ) ((256391473/108500000:ℚ):ℝ)
      ((877/1250:ℚ):ℝ) X ![![0,1,2],![1,0,2],![2,0,1]] (fun _ _ => true))
    (failure : tripleDeficit p K X<0) (cut : SmallRowCutAt p K)
    (hEscape : (1/4 : ℝ)*pair X 0 0≤pair X 0 1) : False :=
  HlawkaSchatten.MiddlePrimal.physical310Positive0TailsG0S2Grouped4Support16Direct p K hL hU X ordered failure cut hEscape

#print axioms solution
