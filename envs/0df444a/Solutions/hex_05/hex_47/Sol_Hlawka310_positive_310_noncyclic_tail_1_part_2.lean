-- Prove2me | solution 1 for Hlawka310.positive_310_noncyclic_tail_1_part_2
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-12-01T16:42:41.840705+00:00
-- url     : https://prove2.me/submissions/f87c6c81-465e-43b1-b39b-a1764cc97823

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

private def supportWords : Array ℕ := #[970919082383403586381423026908115260571043241132078468102083676375216652243086331466224006189788006428436824810869945193147100600898209358010765483033813381229164936483282522927899684681733832571718225289416523774834129527515881320090478787360831452164981201486101718419335280292839328858027673742466188313494523055741784018803143737205234928747324768650310848147093868137017583256764338881315722160790043885859828,
  980089357004137484543237235002872621288469507986804878623657414246697809448539725867289580486363999098234966849191309827106754066279767973318267842590361604543849998263970917347334184152608608413928345516250081365687427147621554129318474486422345302927962298603033920160116647303825905316836647266619539263697799235413260489663052750129145257687806112061757927664779108912814102213244512849391268739797739870051770,
  980332926352860643278396075274576598192225390619443164232007621160131269708741099663852917422209631805288862370125157809188610067400275399950760620271987966854445626180531047672089202283069970569731037778014486333555653372353089367111364614779014049414621973338646939984460264208331836295732174754848238936012915472812492681825610822370091411708520217799650521262514069100692327901087281257720151981021217443734794,
  979582982288028285601776079368220656493860341395940852490147204182873510618002342894536821101130787016425393157338969258565455096479491817702380986073510697863128442412707519831787484438111703410907001653446334572196341763863652082610465308626704637636434830526747298087579840512491939543293376046047318455714367911136545587197193931735881204005725246295265521932867771437820604727563892906375751118795779543802899,
  843647035790306648306216383460724202721933513704158222982665352221987123489601596383013119053355205565910274339284327107838429728971514920576046918437750454457202542310097546487637369060473415092015230968814485463762571063751148027483858385417956462232502646301991569210245675683463991711042811322877999768636820801793501215745884417241001135468274678405341431185101761668720064012376181607903775378718887473653805,
  450263974304878053079861121149116645591117224935075745149069946056523994523336674079598364233396824633153217671580920773067225335087340270419453671085231327969089293613884304763928425274458741111031755322082467633432885003420508676481656705091672825714571515447184760091097716722135575729356897147163117102542203801796698769350580904125364042780522128553293144983995367901921480645877518969741597030090678455152033,
  984676858671176966663608444172043025939431279165302599696010614559341084396967882471396118920997168397212352600934616685958629573136668244903140791032973668117355787505134787683728521032568956545230786477241677325273632383597314100462683604834685955250972010832615744792255230727184151693552239099357858100587618022217089908124356657612733661903765835209652891630716799423681901770410910527618506572840531782282805,
  831658012796532380480485060066411542331382602624911510379631653337963099110534417659329147724673741032892928189390037612639749023064253129018402826115003897618514038123405730539658997752395378177206850438113635040901649165402290867463413733481415794388809813911793405151857177682134824779088045408772259634007255520557083206764644954382592242212558786767478311070059046430877806552269898157398369570956766512713593,
  984813753972634438408781959305635832998018600119818131996649261883552767162196374355018790170365403565658913989494213012784226275417281697371975754411411476440940261943655196196983410000995334956811874229911996263109406124603657755488924479140590354283346633527258014202705157048890175138370867813962287333812842879319881350704713962475653925189269225372512758508106500794183385496619861072516789151348193040070958,
  949706246163403492580119446978166133525798045358721213802046007232870703112808886017006199432009730346905086397743265485188867897602936447757097210395430227176558775436078236777492568520121881765932333923970775289213729361741700633834089893524789265663006409576940857040357305257321889552131657224347998134377584332339737199739443063586649505883713273249426235881636656036258925393073733981903549298406768157429554,
  958150633485636715866575459851511248252408249900812833117009957857597139524046560849261392121192095649118126357052906987768510785163829804676850585171662091150221061200577758046366227014256167338974296028094166671609043805830601118221059456236230436328368906140373592462725266360385650943640768531508122889163423090351852179853871046006035319399074569068003438907791365710830549451482762223933407263031314919359665,
  929445849965558472157096524446982066886405832883435977059837968204893661894315305177682999862174602592738095134302806159699178521939344287062577774243287157508651089944461304095684641598966502891159010726559321208360426690387747316249913381186442003106274083245633156325556526373893481952605761647673177504701550022958323265339939022407281987050874955085240030964038919588229737400909829812127326341901147590790916,
  1022441960180636685213138145123348319218066313510134732188856015780751297264115440827465175657213357936920073173792366975972408444510427445030417270068180872753259876440173688322644844912888510917460282972020892369420579260495868974831234743791204290295874101073426246281699538179220276852451416148337651806485768475708794237348531243802372678241408871791804385956124752514151028017881727080768519103919001491169518,
  964950496573367138520262364073533025302267288896589400774167244692439817834802775105580480079490667264754212664769290737721234279280782124455254469999120298062534967013310571626805674290770863660270450179159401871513338142614268752083481441905010262245870161320559771853546566127081540257648297788567337353137729972687088714929588224676682000250851503469558097970444807605968785500244234679543641465533820078444918,
  952138775327305753222875756791147132010598340666969966937276306613845606805707257158100398432665559375543553206408510334922632373292686107597618183007889197543820016430679325468567453992840644606652184472589423586893230553886803818735794006045025826637807963850409910291803796849497259232960935965387055181985612196529028143423914552548403982020167639776364214545606405482263770422412820097712017611530870331353724,
  1051783145047985038793033050374480950685314274738145571948776248318568826118039053596985516757674788362070181829364560712868768237391216909424477216259575312241425915002302290123736238638652239460783401988298470767511235415008468701522947305463632776848103432955033721553028735248200396463039942719254751374923215795334074147108514210956896551178299244839582854040189318900683680944561922789913825329234870030550810,
  760460855208275949746950763854523135811159995124476540646973181340219031752115297149735216742979197017869572739320969391945239593179152813400682955621689019286433237642642453201032104624601099407191833144582830867580557541848099554056723254514114490078048736972121999363500621445743500151099372255825368348202285256151000284366372658960882460829246178650496354412578194929265726303070370436922506385096883321495281,
  608638002785047845180070097099800798029868696404185150465047076580795304385390173622843657317005206878077481700083602759808222453054376817037638459956392509324763550538257107478853756914845879319920445813668728628362373665577698393230695237443319629141699771982783304463485324460888995207691573028643891056132912942076686989709235810200202124526876113511053445125076955671399365517628775805887564626474335965403481,
  984540768513894692851335515877451108865199001582463278927177051866648812965259886301120723431871101918895911885085234802877691191716772626168907527425913513616083901563308164331271302583379712025930157283052060444208154059704576628906570203256513709610243867397693246938256321000526972034345504688486074853502316149205257729850478567030008509817676272036792773211895828408764903334028431893707301882287670917995295,
  628505727465713103246483522938319686586238301840081527298056042077326586512598233660755759989941126978113719807392786062994946549411207476094797800987602267180170489541807277470155501622072232717480999302875665081030177519513241416889473807323448919277515043680149092844548698904304307342964404081217238932428564170125463575795566739229331611925867830724445899045491678677690754107634301707093176430202565713586594,
  957100909544569694855955723376022787946702149500955687680716473999087871227197784202042123235655805931781514100448091743513407264325025851643062088861468821807245632575103787658988820367128721726390359452151467395885624332610775841059667136470250632068173362575163727673246102822852980258941934008308180579618666562132093998892245572609174030429040944396606681411481470233967990955346818719929712885469128845800453,
  985154892412160256762535842985603564701013721445950663380708560181195460047181660937624782630427904885359604420841659282050216163607465123758275011427193477830804213311525805023522381489195848018140630578692307768265093230122195893821595817846427612219788765825722343956913375378887088944964352970890981625025705334633838454798458449782780486082985870478914000259208189572959455743420010921323761257171874819837334,
  1054263331208263835795522908700714389471167252239146170566890088198950243811967187331317637594661930490220776848300345896929062718268230867950871818742325769934429655640765642948804903711850243673439168714020663156430838879460842990902686295880686722517981711792779642038721020097031220995809528352934432881206793243991711861271673574838221690025043251184224248988316257069245852357521117320387186938109329396765041,
  592981273164909797896689088057173920166398353263720107739788695234885476297327381809871108073098861639695972843197726560964711222395292200605143272331467940019270945247769809594660036499464199715492920209188136287226395226398692675633042563086737402135940074443323760648064529453367987390678746907389059141617272810612448528710068295827996908517317572282786141953770656707179403250566265514597646277871401022755299,
  610497418293842113135064312166757629681089288648682611065252645099218273503867700965728969859778761809008724169048430997627747171601250228046248318257479931683532351588815270042178716546442779723075021940851190352548494708380352850374839144450589510534968579519252845060194019732940526264517363212299885573772029365743183306268250370455502257995988471602530697472714843616653714744396889155213649723181576376409862,
  767741320252896230003392927062147837565896000004185789072107596553169278180375235545750770941178790857647609515956913493291654254240801580999950431636302735892567242261551786348111729453883507606310453642606805913285535214626784582614906079426581994586022070126923827275507567744915169891978375772624465130710907132796714683544966985869957268202035950553556224366410282734726676393953609130886614051533301508656621,
  927168665887702658053478724045144442161377997196366132554027930349249924845663522574273991681244746797879216506655912266569358819785752675086707838640143831932743563721084928537578232709737502210007325788418444112100195495276788344233501726939496652696195935183197047877232017227684032326887953506035714368284245239401469213821226599594959978180564733895461265833907460416920630047741210693737917097944997089245202,
  853890211508434060118971761211730506915016610111214333346528180092972043193657253621626646632833096649211580110148712112669798458266187115780337752734906327643346247132339968615466308255329580921559639125522930001652210568846303083338738714012411041420449602921971444329555508741542464524365446180484124429294755506334957958503500477920320126752993267564264822781996349710879867558638248098384976909104723370808873,
  1136146437658517167151682412010693292806799437364392529514601892512377646501419616338929612587649659719796289176368745088348342412910023186599216816344145265211065928058215329538672123727805173439799138418307475278102380924216234178473626856751312531367557198687051494504942043095309736516521802608835673358129770553983815315979934633344618635642406489791911149580707445033336617836075774488113586649507233011299581,
  1150606352240767533168853823720173915228054402913553086753717201287319679684043704437459093249167865696580191679201452485371932680892856081093490672372997077262045688482383914871356220383937451774790795906271241028005632715603799255645230759304162063981420597477124710957446250408603593896252493851367464689450519157661591287998358149655627584504171214771871746326176241979363996731773132239731618996109059188609533,
  706116974172635636431612690481959235564119398583985157249412146018496973008787502699576814783439604994698256291553378583469677159553842177824220703587218946842460093870497725955111475054557270252873883206360504153744852024008001397136354765761512933822905289114562484319445464864057237032503448139465646781817847106718113948134864439865655900672405470098944487179026074373011716945163778310881228979101275118418632,
  1121636342659424618175003361266750633607573555797077627597801123467549108123778621182916782077306519730703066474845283962957525970381045922860131678681896678790772179224846552871532943451174764431369017926354988780293051219594556235107970939372229152492565619938680890778049868425722406464793362244988916587115946977923888371876310301067931860732594701522766660447828579104391720454009917751756790308708105070796481,
  1112654824790819586988020145709204419320961273130486654734519797994766653281982041337606446145128231361169454898539875484471111956541335837641264607834763597832296516355944745309169376277383082562809429780021389865468340085294800169563400143206738180278886124944502656220936645446851558693186251811884291722513383828814338897842757158175737127805933917186081134677315424600998815606127198774484116356738753964775627,
  1123338968661309603880974833507695497906124037738519820557115205943009457901314552043117587064601454159282269730356917768757845532199746813930859634337239063475067764502048036331249920082637048708603309120169250526850361123603981858781695880503375921130710822310695432343711957672985411300513310440785194569663461858381106430880412535685566919728352107991726312567481803486482157009979652839773806680028794054841460,
  793147710363537101745978021516108524518601428269140664981525219949479138361963965587893101638875438023677244584350211102557392851570519580543611708793385291528990178613018514557165708058430719255968196226740340962264302074212066909217799386811573872364897691818831790401497303143093603839358002449319426544327437172493062521931365201971552044564085250222659358362311257114846452072186435834509363859096512276979970,
  619366394880251920256574193252763664329340272432815265147317408995961433124321983073186490264557242304757859841092038116592783519141607102886344418979836448641493716119051156516834311375193853664655863150373524939424020858196970427781385702191214148621174777528893080678423429470754088575411195436821100583632611557322685304912240888222544876066901690190713314379657286279456390121976566059007591974759277632496024,
  1004130253913431057961563009307019128393060834033031800220292546209715911321637058555882844381703747719026380247089262466505985558141008072195206558166049002867119734359344814553259265496463190195434877992319406319211742652292951845903323850544558801403820287503976507147248943616814546460711262153816736773919818541234940561070054248311015272942813226852611595677017383668061207197796441963342074403024519518005686,
  810618501724182010518558325458232762206875827760339371252330148327346077589582304128295229224177993776455825126593255695308444083148823330336127600365618230412721787906056316044388417123933828038348587107532175562912392542437185228687042237201159213183058056437420481872217579984432129488764189348915327040598872522328756494126205141482895861014896630979476304951652949035224625966365071671886394124685791898620370,
  616510941594501593538266970367435929422186158250540996276662113957491684052934175964878855282408449352953004961134679039803218246818114116100307654186189551880716784435546982452780534999539691232841459323603477225101314422758221069152036276830445294741503247792106709511535988351529934132366195456771773699295681783134991499737018276246251370757931953797605132301114021854697913240920170115816863387234075708801222,
  1199769852362562835321062581675480373804006603017381235174915618381993802743728571130632242721547758254594858145473143440464088798108081929160051612348790350307928164108612245637431802493676288816671370206050933763595924547587864086356321385778530155158865262075920179341887390909088248993523677103223399754911187948613052190736843758931720739664688240894368071891986436975968417125135420409807472080107620615588345,
  1076057761367078139777566677481177207848861376415715147746513545536421734833483719487348800572528961532626468126607041517219271753319032999723631347489936146960516871813972496747215421670454994353977124151443443308710712433960364296729979689911939222211975514675464827310484773938486469133501712226314576486873452475690202799994424843480013287125964668472059717463828208685510941447779751056851061354091000815318721,
  1184642873332415656203267643167047250382619668866848220913936884051877830640817348220137499179773611915046964481842348139775961797684387968827109481090451823700123791599586703917592765464653831453600851417109372723470038944129883598431911523192742057624819934250409327252854988355454210678850704547453117800829628418713665350151917443578416570238931429196063724972901983506461576642619457623450207412812084973125644,
  1046734110890774672481214191097926801584194083191443031778243145595750853514210344633012183302750805608234835029022127331296947060503682032317470201105892351962556926222159267853738798304238630480394338916847368478445497045544763646292716888593956485941629485142044700333203036576647154908067708258415459393818803497412092389556444982103235234963580269614506917046634713009872893421242067041488827028994949268138696,
  617760950692117056691168907422299946036589280268258462446148489370833316266695037748926953079825004970365666758461130864968445123782658504532988389424217662003083587410312821125292565819817839310241832304840024840252296614797406172557399288085204519891158922655717807787122204918755074860069377751487183182391028772825438260138739934112764720313234962253763130592374185561035204022218069899690092070477257712265805,
  22889015786803203702660180453092120756623092517261575015208200910810646260464533278990592921143808213364]

private def model : ClippedChartReplay 64 708 51 4 where
  core := ⟨⟨(74512619/65100000:ℚ),(256391473/108500000:ℚ),(877/1250:ℚ),(246134953621/1000000000000:ℚ),(42795567639/250000000000:ℚ)⟩,![![0,1,2],![1,0,2],![2,0,1]],(fun _ _ => true),
    (fun j => decodeChartSupport supportGrid310SharedP127D40N64 (by decide) (127/87:ℚ) supportWords[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(4536743197/1250000000000:ℚ),(1133081093/312500000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(4011702347/250000000000:ℚ),(19887659933/1250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(4011702347/250000000000:ℚ),(449788641/125000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(35545842311/1250000000000:ℚ),(-13238387371/625000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9938245791803/10000000000000:ℚ),(35545842311/1250000000000:ℚ),(2204839591/78125000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(9969025338849/10000000000000:ℚ),(35545842311/1250000000000:ℚ),(449788641/125000000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(398758258517/400000000000:ℚ),(35580280273/1250000000000:ℚ),(1133081093/312500000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(398758258517/400000000000:ℚ),(35580280273/1250000000000:ℚ),(19887659933/1250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(4536743197/1250000000000:ℚ),(1133081093/312500000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9938245791803/10000000000000:ℚ),(35545842311/1250000000000:ℚ),(2204839591/78125000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(973553671007/1000000000000:ℚ),(304580313401/2500000000000:ℚ),(19887659933/1250000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(3/8:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(9835716135409/10000000000000:ℚ),(102200444031/1250000000000:ℚ),(19887659933/1250000000000:ℚ)⟩⟩,⟨⟨(3/8:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(148987154053/156250000000:ℚ),(20237986937/125000000000:ℚ),(19461882057/1250000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(48702294747/50000000000:ℚ),(37764899217/312500000000:ℚ),(37314200201/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(344697336871/5000000000000:ℚ),(37314200201/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(37764899217/312500000000:ℚ),(-277783563/3125000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(4746728884449/5000000000000:ℚ),(37764899217/312500000000:ℚ),(284315380703/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(4011702347/250000000000:ℚ),(19887659933/1250000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(4746728884449/5000000000000:ℚ),(546659254573/2500000000000:ℚ),(19887659933/1250000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(973553671007/1000000000000:ℚ),(304580313401/2500000000000:ℚ),(40203697613/625000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(344697336871/5000000000000:ℚ),(40203697613/625000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(666645432361/625000000000:ℚ),(0:ℚ),(0:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(344697336871/5000000000000:ℚ),(40203697613/625000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(4114022568767/5000000000000:ℚ),(1058326099669/2500000000000:ℚ),(40203697613/625000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3579740796891/5000000000000:ℚ),(2013702761249/5000000000000:ℚ),(298628512549/1000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(273719829389/312500000000:ℚ),(198207849553/625000000000:ℚ),(40203697613/625000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(3583033165853/5000000000000:ℚ),(661910400563/1250000000000:ℚ),(276256877347/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3579740796891/5000000000000:ℚ),(2013702761249/5000000000000:ℚ),(298628512549/1000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(4114022568767/5000000000000:ℚ),(1058326099669/2500000000000:ℚ),(37314200201/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(3996654377497/5000000000000:ℚ),(65762106293/156250000000:ℚ),(284315380703/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(66122901403/80000000000:ℚ),(2013702761249/5000000000000:ℚ),(6050960643/78125000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(527121500857/625000000000:ℚ),(2013702761249/5000000000000:ℚ),(43736028563/1000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3930830838097/5000000000000:ℚ),(149491738931/500000000000:ℚ),(81859240767/312500000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(382619428119/625000000000:ℚ),(633122033297/1250000000000:ℚ),(298628512549/1000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(4126287366729/5000000000000:ℚ),(65762106293/156250000000:ℚ),(25049402239/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(4261469141503/5000000000000:ℚ),(393689468341/1250000000000:ℚ),(284315380703/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(7227791931497/10000000000000:ℚ),(633122033297/1250000000000:ℚ),(6050960643/78125000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(2877560714479/5000000000000:ℚ),(1449638777067/2500000000000:ℚ),(81859240767/312500000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(1518146796743/2000000000000:ℚ),(2013702761249/5000000000000:ℚ),(265472543203/1250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(3/4:ℚ),(1:ℚ)⟩,⟨(2877560714479/5000000000000:ℚ),(71394701679/156250000000:ℚ),(962197476339/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8895152651119/10000000000000:ℚ),(149491738931/500000000000:ℚ),(276256877347/5000000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(3698186634917/5000000000000:ℚ),(633122033297/1250000000000:ℚ),(43736028563/1000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(273719829389/312500000000:ℚ),(198207849553/625000000000:ℚ),(37314200201/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(3596657838717/5000000000000:ℚ),(658504232347/1250000000000:ℚ),(25049402239/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(4341309625557/5000000000000:ℚ),(149491738931/500000000000:ℚ),(61098784669/625000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(6973969940997/10000000000000:ℚ),(658504232347/1250000000000:ℚ),(61098784669/625000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(3583033165853/5000000000000:ℚ),(661910400563/1250000000000:ℚ),(31861738671/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(3930830838097/5000000000000:ℚ),(149491738931/500000000000:ℚ),(81859240767/312500000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(6305305560377/10000000000000:ℚ),(633122033297/1250000000000:ℚ),(81859240767/312500000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(7048878598757/10000000000000:ℚ),(71394701679/156250000000:ℚ),(265472543203/1250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(4114022568767/5000000000000:ℚ),(1058326099669/2500000000000:ℚ),(42795567639/250000000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(22876339/16000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(22876339/16000000000:ℚ)⟩],![⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩],![⟨(22876339/16000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(22876339/16000000000:ℚ)⟩],![⟨(22876339/16000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(22876339/16000000000:ℚ)⟩],![⟨(22876339/16000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩],![⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩],![⟨(126914436931/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(126914436931/10000000000000:ℚ)⟩],![⟨(126914436931/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(455196058977/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(455196058977/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩],![⟨(455196058977/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(455196058977/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(126914436931/10000000000000:ℚ)⟩],![⟨(126914436931/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(126914436931/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(126914436931/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(126914436931/10000000000000:ℚ)⟩],![⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(126914436931/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩],![⟨(126914436931/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩],![⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(140820384783/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(140820384783/1250000000000:ℚ)⟩],![⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(140820384783/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(140820384783/1250000000000:ℚ)⟩],![⟨(1010143301691/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(140820384783/1250000000000:ℚ)⟩],![⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(140820384783/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩],![⟨(140820384783/1250000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(140820384783/1250000000000:ℚ)⟩],![⟨(140820384783/1250000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(140820384783/1250000000000:ℚ)⟩],![⟨(140820384783/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(140820384783/1250000000000:ℚ)⟩],![⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(1010143301691/2500000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1010143301691/2500000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(1010143301691/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(140820384783/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩],![⟨(140820384783/1250000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(140820384783/1250000000000:ℚ)⟩],![⟨(1010143301691/2500000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(140820384783/1250000000000:ℚ)⟩],![⟨(1010143301691/2500000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(1010143301691/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(1010143301691/2500000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(1010143301691/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1010143301691/2500000000000:ℚ)⟩],![⟨(1010143301691/2500000000000:ℚ),(1010143301691/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1010143301691/2500000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(1010143301691/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(140820384783/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(140820384783/1250000000000:ℚ)⟩],![⟨(1010143301691/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(140820384783/1250000000000:ℚ)⟩],![⟨(140820384783/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(126914436931/10000000000000:ℚ)⟩],![⟨(1010143301691/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩],![⟨(140820384783/1250000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(140820384783/1250000000000:ℚ)⟩],![⟨(1010143301691/2500000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(140820384783/1250000000000:ℚ)⟩],![⟨(1010143301691/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩],![⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(1010143301691/2500000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(1010143301691/2500000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(1010143301691/2500000000000:ℚ)⟩],![⟨(1010143301691/2500000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(1010143301691/2500000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(1010143301691/2500000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(1010143301691/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1010143301691/2500000000000:ℚ)⟩],![⟨(1010143301691/2500000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(1010143301691/2500000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(1010143301691/2500000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(1010143301691/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1010143301691/2500000000000:ℚ)⟩],![⟨(140820384783/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩]]
  bank := ![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(-1:ℚ),(1/4:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(1/4:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)]

private def tree : ClippedChartTree 708 51 4 :=
  .split 0 false
  (.split 1 false
  (.split 2 true
  (.split 2 false
  (.split 1 true
  (.split 0 true
  (.split 1 true
  (.split 0 true
  (.split 2 true
  (.split 0 false
  (.split 2 false
  (.split 1 false
  (.split 0 false
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 3356853814172338355151981666667549680634223393806450545066221940030133426673661868839483066200477082342286938822650955961589362799197997514437427509828127960601129980505885470148826128103459179300596744790612159882225249616434006091012122843189377 (-104873769211559401842273/27125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3352294298834543532604514420442750711927228562494909487794105399227675588106902912252597013196158109361188062748880619207670831282258672162659790820443097483148569349729282078825996449386711558811151554927124772170925400363740193203071208440836225 (-20946264183517265134863/5425000000000000000000:ℚ) true)))
  (.split 2 true
  (.split 0 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2778412756686787433920512966669078753603222501591705646270993081372484646090738931713258075519654078390623922995463292062685719357221842170726477134699798778619174441661128799820914229727198462164312715787998262430431986035891832485882793127387267 (-372463878527788159552119/108500000000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3357902802239742242940695354037134641387511921799924605919134723553807760474747427960493695046214016177510368518150927495080784346906917905291261634883541680771471369071927990091069110350929230687877989063862671632366748432677795140528312833884422 (-104906539818288755410803/27125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3357413771103111817050438649740748837771613392392028695236142376271904581690946476938957482683712419693913211205683069277430579676123391285269036848337968833707591091461180298035171585309754986872664756409849096400538197641875588699768986756530438 (-52445630803569436869591/13562500000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3357713336860895468227066764244966066831176202586702425441075409399839707512522891104536557309321888349270408558036011780238840395035107668482997222750383669977357399194103382548783955859925905927895650011477694927702937822495778073147267685310594 (-6556288800084178534527/1695312500000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3357851620019583385790799185346462635970287419616012684797336672987966078756230617321537110368965197682123608656166887824731161349503760872747181357109550550128823532927953604935879595971681022261124012920300467732046339238251647333847465733472386 (-52452470892604626018813/13562500000000000000000:ℚ) true))))
  (.split 0 false
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 3356863868287850562575301202130022055181556342015445554562871901448582492085208135409692646361667500662895588621679274190960419104857858880766077778414515573653212881814455316376984286212466230825747495970720376098358189062172750082453821872926849 (-419496338881052196146731/108500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3352157943148777260607454731096533573838135486628350907717442380275911698059039979885984362827060479589132866839709146652303323856922037360720648159785818003353098769467379330700710250941524751975738301467463191896884797741585742934380767830642817 (-104727063610661154572457/27125000000000000000000:ℚ) true)))
  (.split 2 true
  (.split 0 true
  (.split 1 false
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3357893269062857841196332583056644440494045685783876738882676144226118709121110206081053588429079970545359957210177910490567916273916410401286018247329260119253309664890721851529155893595368938927149745707787179253456074630136025161922372738302214 (-104906242069111511872713/27125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3357847712979876707397547401517510503808384019134105435764085274990924772300882000453781883113411061441978883041810778821547932240120006808780718373288871911080641948188390969402094145432391673466529180499294534072588770932910784153365741067124997 (-52452409569207099890271/13562500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3342593327618095517256096891361047778894327625874600689781031859517196006764637265365298334509280085064201933646998159468268235779800401362620680674171688848251790033939631431465136364125153907613570788807713824853482834422506182292346585462333569 (-52214124414772295058273/13562500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3357823697709145693056713604645067343087277908894789068569636521635899205077092012985465437304465911718844303484183860012380336817737395900769016225145121315774113518204877015705927591827617637915607293516686058240920581492595345919334927379755138 (-104904070058035429442991/27125000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3357304790742224755062294202098956759559032558447399500187805994881910133129944960966591049291831638329039560092097505848425904499518961865593394993159133128142096892709397526278560419612101070454264450726263185747926356965048029202948910378991879 (-104887856197945346752767/27125000000000000000000:ℚ) true)))))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3347749213496731662860664226264557444428874274265560458016578134914071339380615230129783822854527004111713049796981779927806375620626162242421991267538966830443004018662365869844531828817521347432083815796311691346981834638812866422153729076969729 (-104589326367238324974987/27125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3347749213496731662860664226264557444428874274265560458016578134914071339380615230129783822854527004111713049796981779927806375620626162242421991267538966830443004018662366034406782809524590949124940671768515823468406088427596334166259737397903617 (-104589325616651752331121/27125000000000000000000:ℚ) true))))
  (.split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3357456175507395979602736274942295604163241468756302203034208514525695051674971697503628090543557692061727949149317091934226867271530459757615053760290580859969783234223195440301207266633048856074138716865231594283153615176654396289254280830472320 (-655578683986960433481/169531250000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3357470918070556229194697691237672384004167194004129938441389203285894873305973301030840839073355780613695038465321516900348664698009395009176824079400037717792942318727520086503299537482930453036918991572046164285445196182934316775304328913862784 (-20978609479375109603607/5425000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3338797352026727149459443196871633330896186557697316152008489949125684433015606720011277841059872179801982305002130569870384551283575873421379937662769724348314611270460966859702573819205787644195195688463024267306802671679012438830370905394679936 (-834477242970581348829/217000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3339640803758624215630659332998555278254998115389930295304421516106268846303176570156131564988888126635081054975941413323266442706014090037065021853394937167252878372781584664239596298098292450562344908533675009562052535747244288700255256168448266 (-13042000645904062403979/3390625000000000000000:ℚ) true)))))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3345549810611136554611153878967140405034847538419749914560166120126571117141782787620081841810933672765527817004713967704338499729629383404566577628698293107119629532552476380621934819036995311269457871002946377067662720103621350210107847993540865 (-2613015323709609850947/678125000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3339136847730314112543203526206118189016128841872777350251463887005605165877832082084346122461998389187063602300566294269243114174393679877303674779535097901384867592270808793248000310348820699131324009033762624413800762436813657397151080884027658 (-52160131250487488677359/13562500000000000000000:ℚ) true))))
  (.split 2 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3357854016337270240586761992116934171579371967819500964415745594257271345013246568033968582650642915607336411519291654097961836721996336009589144108773591443146065922653301686920212423157085505289820799886795960351922400689715434456760451329654914 (-104905017811666741386741/27125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3350637635858080074586299271630851798209056476073235363781356838486022092049762911592216580990090515571315137832398520986095643206997829305921974714402922389637938890516465853692769741924567588539300846967243854770637390596183584360566012093501570 (-52339782813028149478089/13562500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3342846816354270192470763083187186741770978831160246633213846820860005059771454649728885752754478407805629513730890398948219311406210433847118350135869992686257626472928512116841546636340316076925579177112826315137616709965812356677145698690998402 (-208872333515292050939283/54250000000000000000000:ℚ) true))))
  (.split 0 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3355667610870432783352635780606323922849824657530609023581610809905979387568798217932776059735126786009818844446308289090335643599026670411914251070503090057314151931463821928877933555250449562676349732668546548798776124148024149159145266881360142 (-209673420694718103580461/54250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3344644419276422064150103349734516047728643995228198333589930131923914154825835182718922098049993992936925440855834775167669071889253481614068221827494325401053882507335793399064209673911663734478757008677831748498227218121159456229404037484380430 (-104492328598792626022659/27125000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3345366049510261109784723429221220581005046023498726539682106435285065238601515009729087661633717897400397634119313927844898079968781401196752788107565152038112219187709404631401696237499377872212556027392592853701669681373601427346641606514286722 (-26128717809873035107293/6781250000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3338174257334292817752449096724385757636116904371313443031142753493838950766534396718990198194623344077146144590609442208809787111514890067100820227797875955146562540232109486162089135253973075589067078742756204024194506811012292100532323522605186 (-834321506714784381627/217000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3325305302042011154097001368615591412251675558348527990922428474484407898659060251700524393049667788778200497809620191978169819265472038657776307453164453290249141079954056067524341218447618288421954438861099248790791193873179667735711889045668118 (-25972034993482655073483/6781250000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3357814138485330032664351393046753005161545411590495894067135950004916997276491758711564775029330872935768256975750780554467880687781516947124553827211672042686064051932191511949458722642159061180473140948723377008256615947288365676034385563173142 (-3278242899955359045189/847656250000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3317651593584977035261072904936349522635981795278929782273511567310366161152827846261997508551834633172726762294824107197685677859646884070711716764327097759120106945033769750631204274108437467164131767268868604595827837439264471359484752166207766 (-5182451281891092756069/1356250000000000000000:ℚ) true)))
  (.split 2 false
  (.split 1 true
  (.split 0 true
  (.split 2 true
  (.split 1 false
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3355540449751443375429518413092190770408255508027582361730142989404479146375821991612309304855186802073720479518872383633477797386235776187158721524837194555634347781990117118233868356217681661776979388028800968278233110222697794782161439061000462 (-104832739733647945078299/27125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3356067327079366792361354500454094517327917681112593908220560239636189255670239649780876903734803037805257978675756404685826286471694526508662614777549476927548332326204996767981234036760380534929762294618038262215500382015914220773853977317789825 (-104849196884191943278377/27125000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3352264370910389136975859844499598667267788880616626990830138170899132773595550519343426914552600437735609070599352001222868502209068468170618271329886098708520129760778416216958750319920006486693340896372576264117819212534904112480491525135221012 (-3272824607041100171883/847656250000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3341446116572463486667965785502541440894573210771671049771182640227573038732055357988466082029956567378965331799178964672412613471721277254672018302940451182787322616604101433678004197917527973095248564677629691958260911269224453346305405171876116 (-26098101963837275271309/6781250000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3312741356316170685980264152114214952003349781060127124768658228233650806495631363501197729659581796315648655991643002490646318273410544526817264633195366172975410400028038714913538067081539596197416895642742751564470810133747106919636092283719810 (-103495623321339412907403/27125000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3323274344661639870659467734022216145346178363669677501789295993864664160181107038968528463432025277673457407027731186765874779404937526885051553843893245042731046210343363052328766010512018929256729690816785019826895188292779619750120072098955542 (-259561722670322310387/67812500000000000000:ℚ) true)))
  (.split 1 true
  (.split 2 true
  (.split 0 true
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 3356849594569454958685366598158323913848983240690644200832558292409956894008694450346923457912263556100415355967119768178618225012658868482449535310472662036003446948991626437880560402891449382113531863084538553240788150607270354645080384806928660 (-26218409335478784036099/6781250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3345500581910830638520901119225573492204917058543123131771436933192822328960546346727091171645618977486497150404571134323901490610360734030129378198391389360603005164923789579139566720287196934725328679023449502114590535487605462192366209271677204 (-104519076058958462169963/27125000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3309571184298101591501065930006116877980860446046306575698217031991913696620914402432278255163816700839791526063548628582776625132755272279987710508515411341005551935283412786767118907420235224764147867599262741862126965541599893472786057121026178 (-1489535780453926746433/387500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3074555869546270107250386470692150583009498822982303083677685871308724504401527786499442162530923939682967365602445764844295156783467580610900088621183836866690451470462843742730182116339658899859486825243579375263946550650447271298630328103813398 (-104498570838139467298721/27125000000000000000000:ℚ) true)))
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 3116135367513610123945719049306065840026278069268763453249178610977639704147705445341993928789688954379696738055911152831575641995519942826577219817717946899290358653758770154935807322273160036806047797271556888938967523067312004786548684001460502 (-29814986613634482691761/7750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2695312001690669191916678263139531802313668685803227858903528406397435066004588491809755766070443084205272818129087834068296331592311987259647327888610997059500264862488958191387052872788920458287188998961131259333828626063189489179284622786511126 (-104819975231960882231843/27125000000000000000000:ℚ) true))))))
  (.split 1 false
  (.split 2 false
  (.split 0 true
  (.split 1 true
  (.split 2 true
  (.split 0 false
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 3356427373811810948674003946809517740614631667976437369582385716072196946988159998938061616665943417368726741036130954954645092987235648006391129551600641983268890450778040430131522811257780238284271628116158728985554250219735398697723624511459456 (-52430223952212440499537/13562500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3343494837960034471106668481029663711712143870499175678735298682780017737961661582466659770187904772587202712437855395842923612505067730428191943478260562904190829507857154107230314168960785263501024953384779145616306232807822683414889124575834240 (-104456410984038266196297/27125000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3348593498730432388131037462718243894271812902740796542236814622969080232374298228837556233347104143617786622510932305300610213435775406894400964205674160686846728373865224307093094537843240322638840157725560688214464340101547639578610529827897473 (-104615705321374374893103/27125000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3293500123449880141141744709570017850457776996874134275264661429559201200000997393357261038661268898403113870599148541405266820103468287885259772851494990298598080770897685139614387565174638531340708272477406728176035962456519346963878892330017047 (-102894492846148040238273/27125000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3317897502664120509104731850579474634674516125042524670331994484433994596977388912340919074525902191125742048065959619994409704679125772721099597135821637765736220903427128770506087086818584783033704236416576465615291682440556080435425836611748119 (-103656708082093400184771/27125000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3329459292705175699263735284328782449156220903828273530728989653080915774865159795678380240378070578199659522550462760175997659066630224517758890142839350447138776758900161274300736441770412067690073717853101473146708411843635091400415586797568283 (-104017917699409080777027/27125000000000000000000:ℚ) true)))
  (.split 0 true
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 3346450956296036286380671140828986015869289545963008532596093999495966533995749450797878177255494575091374935150755778679279659994958407174733394691574611036581699236152369188136723401094272991735416250916536132812214706878313278021618222651228447 (-104548768376524497607773/27125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3113232827715453931077516752724159891968840401227725645940665654667928042542390043059539945680123163248405488772192325872572020105590852061150173163073573302012792307256651181196400310228882261816034951125684665286754794571753133825754643701252383 (-104528948893975154082271/27125000000000000000000:ℚ) true)))
  (.split 2 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3314772313696541971682804349936153213004261314937949886299222186719689187386680001953368849826301876271986419034653260804808364568756706581560292477039522850364981688184015753461303194943124724785762592806880061205311555073569912286658067426877568 (-104337050014114314767221/27125000000000000000000:ℚ) true))
  (.split 1 true
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 2457565171292113139348244874886159504967871717137526427339924410534033807205544437832191682943200351302029267559758990511363777951304400780492398320014112633627839023173250005333941678265965273893413032481031262093345141508109921801379660163555617 (-52380886488102306484671/13562500000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2929958986785878373826927240476865432148030175975938886971440576484651283315107154926825186559424705285484283726032923204726426986411517197046922460224767073043929150134338897831821376455906465379454423671552494605611151960515542238706145936572545 (-742834631605865597619/193750000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2274182297907786876850542889162569748653376634590650174766609770666439968224268059157022527975823152924769933626127758342460910990205070687839201305389508234550655883875103508949961368199530169888452886505695503205085228146224057888167676843237665 (-1195692734644026117831/310000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 1869864872499361321513699207115244235263491005836768528383974194768721996184521990706330811877247542942844476064724723716749753141234814908598107860552923030148535769971942636877464618971473342884240724474697653091255932629094408216280784555995265 (-41248989497778562004369/10850000000000000000000:ℚ) true))))
  (.split 1 true
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 2741134258263311721380679705897819488857239349706430236071461973942402554183282674928506745738804683202662634803880625577864784588157680429757033268323313312928819490079160748737357341139621337865077566182386922064813437867516802114267813136122139 (-1498392843242795273351/387500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2233340865787985675269218795809733996554661603196242568345760143909373205692087712254627122218896719620543935906609095298016762200626215202607027061693127761214509621329866335236415579673074434860290677183531522275274638997829778595610790916866331 (-103003801482084524132511/27125000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1619828578937830882852129433462834487709490206887025290899869461056089016615464500239821372566471023796832931591751557851108062325172139603128411403511680355690920160272293647068284433774508105120631292417142912181235387538509929658554800138924162 (-25491713416805201638921/6781250000000000000000:ℚ) true))))))
  (.split 2 true
  (.split 1 true
  (.split 0 true
  (.split 2 false
  (.split 0 false
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 3353589769013581375643739169313695741864662365125181459047848034346741765046197878667759669968878231814867908416124346167225372745896534858873792352263118525851134488513063937307716399028555220398249647064528803379302654219050938342428935366983961 (-104771794870005678090447/27125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3342705433610748222891449232002738235319661987323336303279908008956299670105830572520431607632613292608095779826007118744713412703166166966891109822086160766870768745175719281980060178979946118022283897936853448837887102891548192778792442351083801 (-41772699111155862193671/10850000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3330960090844269657682369362036315835768537473581499799870009148453964228872531971993446484442409027951056326637936604926366908069436654707385036099771522388109901954567997397720304964694783515611920309028887786283306669902957857889299048362717313 (-13008100713704920813509/3390625000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3006623675273041246012062504407969495155108869638183996022952253450797599555027731887981119841210805706568514731533665937731045138131241368205697135150365945486498444376244454104147859253690711650763391108382445997974877832904372111088620039991578 (-7473048406084065996167/1937500000000000000000:ℚ) true))))
  (.split 0 true
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3059515042974860368927010820400479632335537941394229408278530382814525091722784082783802800635439528054881237579214369255591642105946806879499009409617656945608408802551190577500584054371204597855450395111476385755213887446017257557733263561539882 (-52400287237555036837639/13562500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2734497734570468766541985406194845404213046706944609923577185096580492897799591716996759985594383132158526311566891346260212384809359250880352190376349088445785401539283835970299964328332646738906002640435593695551408977133115063639330423042294059 (-10471196476725381698379/2712500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2973256540346940208303744946004963068078184772608811599864471709683671691994660409723086057564101958322360356493491777378472215055006986581313835029742165161669788583455445548783147548796098112257251888779076800574593877458888132687445024559153436 (-104644854464262123322403/27125000000000000000000:ℚ) true)))
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2878371945219766168138489738017173431843764082581525432962487086805802048073268434257426339750709395332976838767242790801633805237189073166756351599788860717245391554885459903298620152254654390314463574970608013559873333772550227046322106557350188 (-7492717905975031291749/1937500000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2215388435086300299414677057951425148689576196664876911965703507063937703209738817212178126333182001731341798561449818073689918070083656788598870331472185575179161797578074811310423215073932005950433759023787720172787655281182471288667738890649731 (-418648055824721258308077/108500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1398692788321902119313751354730428757482586738085762220574602853785073791846216506514070003474578505989116722706315580119844750271805537938305493856175053251450022887796991115255717935659482300583181080372733959007266029076307476041935899494650157 (-415158592956378646120763/108500000000000000000000:ℚ) true))))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2890081525549461742236023606247694606959712390781477663507477362525868890177943144317817321998919782639601198384834321247995881695688309271048670267428414961094970443374913217062068261189866374405201751711608497441362491113293590581110876356264064 (-521786272571258979399/135625000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2255937099697407405849900268605375366530829227305817880375040031766721188658864015581887293606801269072660638226724028739094508331899302988452544746928804735146928141905881164191815283980034066855995212616911949986869906825939353125981662832623747 (-104244737210744948427171/27125000000000000000000:ℚ) true))))))
  (.split 2 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3303164238258427472767861138675599019998049169581153409954099891038586958787878599129415685571793972189234597770646027877482729637058689502480635714088036528868647924579611788304827701424681921676797475825059702271700598646517828369795833538101536 (-104829356512695641987467/27125000000000000000000:ℚ) true))
  (.split 1 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3037362258072157010527100987826239719010206270172031994848135810061459902615696645445230903473235479115822860267251987997249828560976917941917060084617944450126585776283325838568426394450465997600694123140895917686949788920039675078234368862548097 (-104328754319577507370209/27125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1247496290370429684724325611467161379943932113706687744168846620042488837947487605125323837189391064264387410662877162120472621084690756611279149981943828927721289942107596270358380299660686341052924469860712671837468079173388764006238762900263201 (-418158212816664224412003/108500000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2987895619048768638397676872829643461262711810766232654978472212112912303247078450050864181885786752629718239975789699034608089398563186963647557814175454869285025185815263613817185532425627713527309299701781756144692095172090290978552271176212609 (-26023040624854872723111/6781250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1548994209523485418296328240887878959559019571760189595681191811458890615346401023240034116286770116759608733730650852281872906556486075264745758754326231547789664779895569465651760561837022208203439664527703779568529885742032691363185213990060321 (-208759344725411835196887/54250000000000000000000:ℚ) true)))))
  (.split 0 true
  (.split 1 true
  (.split 2 true
  (.split 0 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2793306574377497840063887134624213593502360925944942963034167531702070626054115122177348564963690686834160393525745809298034055408440803770359490426190779999018725528424022286407343880088374353660468819056824924005864901942011331518439892314198319 (-208320172060850661929483/54250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1820216686364265883798466272432442102427022677124895335853136484746298596366103579011117435742326313136939697911615772303855810117350487953008213944814483711728640931799155440901707609335716793537495967330324678722244428013132187474733304029405487 (-208339900534673511400353/54250000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1985100924895900726721533423328662485993639029488702197819639636128610757549077740695608560893121099878754628027597743251793131096455671801997809095678731497549772439429413657761609577936862082070308834775238360775131237228799375641999119397011760 (-59699413900251799646081/15500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1043575698110451273763433263195312827903683602368714980361659878465055390653806387909668832360318047714681599129630852366330012611577999036246937386308212782997471182849209916033851172185462279489985080558744386574675241654381097312511181052645680 (-415395075113602714505787/108500000000000000000000:ℚ) true))))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2353523985814300145710256984181072675284342631097874507334153249702878891231765536673301994848060506524288218346308931523583719829214009371099140378096521678966076154205026388203586201080658424394506430614555312615888881989443416972055000813748527 (-3745521127978718706111/968750000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2134115289077281824702382307116321116063937717566835478198722411446804520313101092096527075126033762283804570042444271252087680302678946495537139585445132900166143141283911224197879926928472108707051834640053326293099322381169811577102960397885744 (-41830958683013799830599/10850000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 869062299752178826895434348580767808515844590702019652057993735328222265073749317491283384514558466351688982833368592463680409962899819933535869050006353042059351551875141782897634189407270897957712775774446072867759629723345797964982867833413936 (-41622737147909286812379/10850000000000000000000:ℚ) true)))))
  (.split 2 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2554057903962591968417445579998015934119728567467436473415445328916495022240873164187692958163921500502268028640403853080841873182378424026476798332870397312305292785822738012344208443321581874725977994115559384767035371373220026059459554246476079 (-26112670587247539182227/6781250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2332741503924484763637807308664216095529190525179932673360998200356085565516689445450770530215602414859866770314158355666248705449818046275206828581229328400935569955133987704681900321484063156658895846582205225044167014026877644309691819251548465 (-104905158659360171866157/27125000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2306014461120825745952762437366926626959536880225311051534736520776969770918703724650604954715326087117844763125261094466897026284827660286573080047631011535742980292736219915317975566413490631704215216053352118570143942118917693029714503288570150 (-20811557837881266707019/5425000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 849219304630252070617545269489856194108101376461727658821578582131302959518042649340118646738789635751665334786768099891080085571613013575955517551378971420286688341569081900853995923304294118024515986438544748154046648517947127194681081363960103 (-26216846252356009630731/6781250000000000000000:ℚ) true)))))
  (.split 0 true
  (.split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3249601589041123455762073535495793805975643963102979115427878094549247745101611359375086361424022432385391696891774268356803598642718234732388200310514017551293835016047762621977019441663555217389654141309089746027196101439464380830393662677049475 (-14781358779516784597049/3875000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3108872831872017641761637802644760325421241563146561418858742634835775329807507217520512972723699286214054742003575435601117077560996524489969640055257521956490744445690320233228672681201137470761742541026524569504668863243766779989762009509216552 (-51964285832652961381921/13562500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1443791435093919948634531289186757242473160097849315520113656852496718326109462904346538890116651494271318395323669202213008518762166833917558037049316272243633632126473787639113584549552832022783408415585231695685790362894022015223860951435788585 (-52272548329464950483557/13562500000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 2275575053375523434471485355611029195951843096505493759958135006914679413575921347911604732392934109521889472875019272485766151174541713399134985917289863758525432748683729044373946813441222096944346886289963965223913813983240286663408987198230658 (-52086169314228047862321/13562500000000000000000:ℚ) true)))
  (.split 2 false
  (.split 1 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2825810149340678070032972719986618185972935657129320816708172103496618691089082230664932293423510233203755841470831196695661489082460508896424926166812284171531258002069428167086456111843631957519158635122351675980617308287572033310379953195663654 (-104784593591134834991501/27125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2286377184662925867334517615609772671151471281291355184143904066183964759293380202009497348768031774581977613659546780252671949477176054713468134096015516001963852375575239804089006198942170850153036829393046955472121680535218303839783953784717607 (-82930049124264791220407/21700000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2459815313600033161314381212479901063997119617893566117378558614458458264078552653788186331776717124085121579073470808149740169827322470738416480298291901321958733038954806976331468120090881928982820286254855889925596257572446116417642498797945115 (-103749086624864586654883/27125000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2024813639291348952042164470802673054511336643083158461428713330469255308568910271197705412333028384921536992237111476352722746650474469372717805666892083289847145060649476459963014451972214245672509395727111811188741533956680119950241428750549275 (-12998401489985495390143/3390625000000000000000:ℚ) true)))))
  (.split 0 true
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 2478414984499541867298008238224120639924924321041984349627376934940814770470838864399831968869212939511985731937253798852135895733434455883169289643594739812298857058696333810209666928909632782631982278376104330011532410087038550054190224530931991 (-26216503198226886784809/6781250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2167403137144266953222305237959819689828058159298993998896717384449512734273129590467153284886238212450926051102856846300377132185349734261425622016997564925863670099118300408215727903099167112026450185894282274110043945574041181710631854271148162 (-51757498227868340530883/13562500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1906100868541346544423583862836071518578766148843098839777870000328561017986157530857116997531848086295019240679984194028419129447548040805247338309900044451945523868688577114155689802576017395580515985881920909754864213701305470125162488274436379 (-52348231932645764803939/13562500000000000000000:ℚ) true)))))

private theorem cap_checked : ∀ j,ClippedCapPowers.Valid (model.capPower j) (model.caps j) (63/20:ℚ) := by
  decide +kernel

private def supportIndex {n : ℕ} (start : ℕ) (bound : start+n≤708) (j : Fin n) :
    Fin 708 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le bound⟩


private def directSupportCaps : Array ℕ := #[877840022848579063198066, 293215415296723771536224, 466881854238591172766891, 825153543906438561755222, 842441838295568535525425, 442246101370893748385319, 307135303033959305650103, 826517522212621414821572, 822790199001985067520718, 899943329874079269621060, 466384801361575381212453, 848906627030695155517603, 820898689709245418680368, 782485125658093143904620, 461836687897570339441089, 814036714436493458196638, 294210062108926395654405, 895472819309615357693286, 539663482827648484262342, 883471143624442530272837, 878503006732567843006087, 427024187528047560587285, 279346454422584336398017, 856602179918193056020317, 426513154952987971638603, 855916696009666294344342, 267528342588531760003682, 437676677729956240263123, 862396619252826613398501, 267989691220702680187442, 866719606433855734084400, 844779764806203541703529, 265157936135167738202275, 427159853605132258119797, 885414248737515909105262, 275680506599036450742644, 420851553571092304866628, 777694159826657161110122, 234343461071096003524724, 871014689476536784678926, 493915233404930949065979, 826339488009419884439255, 956550782158893473848732, 471998790178005420232814, 912559224708293103854255, 244543483684805198295151, 880008088759921396057479, 845601221583127333457451, 438953322011405552136738, 857795077694334479044521, 855171980598072751894939, 882591572758217860557384, 258824938231857171632816, 260638555748963959549487, 438559167038092131173528, 261940600441076049835400, 878255542959811899384490, 276341040150552011367406, 452133664127967183287795, 859737300141545587031453, 829783406483782299157352, 298457190819669004354225, 461373555543605379396351, 843072828650558324307946, 820866603524955893435062, 454606717351731449960135, 860127834979461079640779, 834102664312682882169746, 861914646683407288135060, 791016763024667067993169, 276784031932278355605192, 826532314451848163034374, 291640326188607253142986, 880168203666501345108781, 856292764592304518736854, 880198648020703841878399, 429528873384014791894404, 879108038315785690642533, 263946575683922591046231, 427281883534560222850374, 857349543264067741018468, 278859345110084659117381, 421544441679239933799935, 270312467842944744759277, 879695989344665614047304, 864377878751054670724878, 262139785871115249197318, 827250422067780677298564, 885489386849012902325321, 262756202413498699296540, 407081347423714942190269, 271412391148050328577592, 423982834280064214971369, 841616055850698384840935, 910137065261085040499650, 262266156651164759795808, 877579316301463948776495, 441139783327514520224710, 944272294116681202780585, 884799741590767730823446, 420204332185766849860631, 857313568526462907193644, 484547404030422732047259, 861868043008854819396229, 231111371713407629558907, 250535108543805216593030, 466835251111117138601864, 251376110870928563193816, 806285261914507622109886, 806041008800220851909232, 427406687236497212890284, 860293314445962131588554, 855018173703348179881498, 441093792918318558526880, 864597438031327863606060, 262993650117637143814151, 262096479037764408449504, 265945328075598410079387, 834811588279643065935033, 801317395080043204258267, 258098778689317246747334, 434255562064910771281413, 806463572426804246603147, 811625215984548501389212, 433243711389874569361207, 424094504631370872520761, 808248331032699231298142, 395061528669009295926975, 233580263409074503343718, 911141907993078181313827, 914708434704491684314975, 911737767895880802904267, 394668653182440828791713, 920450557919930342258290, 908200947070341129987603, 224587908026710875542353, 890737932519051773385972, 376283174982576804432169, 867286680387407553752990, 871785762372791716580985, 861068992811723495284614, 858385806258424928544853, 222270482965951870556758, 860757617990847915793995, 221180900081221955215448, 408632153001145315995026, 900789462887350078686134, 194419033729579899393882, 914932389939319143505534, 865521183396597173015263, 214316423465188795664405, 232336514162307743528110, 371495578262624877082623, 866947847717524710554257, 381097343220547706435881, 744183883867213898663627, 318807047976121972822493, 416322518076797522594259, 263117066775110207062691, 744314997627487433941200, 733365588100216910494236, 174082255049494427756163, 236747212469791609077619, 375767153697382945265001, 817333875426133974294171, 844909320040418815331313, 281254378101396972892286, 776770079843041134628457, 758291246272011953958606, 775235307220700101421432, 1036081720563095671688001, 542397708612547707590336, 147172418597328368372718, 158170713322051383731591, 765970518703467363676540, 771833953442845918692621, 794183516690964072493948, 1163210340377089414925208, 148837471555763444131608, 781962242947721061538361, 990737840184302702231153, 960553111951066035315307, 754328390016404208113082, 1028584541937706183190048, 167788601281216638508178, 501865996056462015143179, 159684481564733785263991, 772471068799662657129657, 373380911915624962478053, 209536140492675357041634, 441074571193531082333464, 679589749961253080604684, 199988742842490565086245, 166247919095447872949499, 1052247264796566686705188, 782570859636117694178821, 180700905921170009044420, 615584517170057598009778, 136650062899900104611072, 1122960086934993402296014, 638368514329689099729047, 588343035725733048112801, 692799451441759790391020, 177032327577434197534360, 238987501249350144490460, 182352682141019794620576, 507558600760245554847371, 991318664189041541652833, 191439901081576837743859, 629133648517144772922895, 1064098797171298414282129, 679237869443331544105720, 101327196575657102813967, 900588548031101421557703, 898325668984881858079675, 79183936695703503472173, 952743261909227729311254, 976877511716088432169336, 963800715784988717618451, 892719353478979947580963, 820851582942926434404022, 50104730833787127598437, 530233035869408115112584, 794221059171943133477377, 854180291089992162751884, 721535104123110909923901, 1482881838664346579059588, 831362246371310200330268, 809234380351176575725982, 500484543688483797038668, 897559449398725137420803, 407852036308410981036170, 775912229539468197415135, 1489494854422571334389368, 692083467136751214622931, 710631585865886735909560, 687652826027376406562674, 155585342881549853789784, 316629699899605520177723, 752209934127043342961439, 128702184983507228834287, 345781806931656264991621, 525683892137022112816036, 171556961986738981644826, 325546197621771444041472, 257941997596338508075429, 374815074034759374405159, 456880140180033464435311, 598794607276904785943703, 213758518133170745258757, 116190283535605074645536, 188876759423997867450243, 898637408736486844381873, 1141514990090974699697807, 96211195980177924684748, 1097067560362299336954243, 1072753433388619561714500, 321417747849358429718444, 1263794150148469375496797, 944007194319533112402293, 171158443393779033578464, 1138990809349643395410882, 60224858934457870999704, 1141091579703355581143361, 1031580700621957780978819, 85610371343762881453636, 345817872141991003391162, 1077795483262437344031733, 1082993267819221854478741, 1250286558318805967027365, 17688630254246732868067, 221295936468529820774102, 1170590568042338068389317, 83469251344290167052985, 1241500935820906533249395, 1158138835873591960786343, 1182182890737336736547096, 1206763663779037629338082, 29199362553284070275549, 234581844180216839892264, 846052663893058942225159, 271642866016929547857880, 1006597954868113143447900, 59787379078105098628861, 33776895597727633159601, 1406034486710001751905107, 1175280512050930751862566, 1962240887842443285611, 331976742835915760765897, 351237864142026118657941, 1107058670166830457592154, 877947708406908505326038, 527698173505669302161818, 2816319591202876762089, 401804028733262965705765, 1408402049470186762797527, 1191789051106941110111473, 1006109814724487506884202, 16824983596391141725674, 207947607272920068070140, 920695101475122586421201, 40379497153019944341348, 182035480639608140112668, 859831823187558495877045, 37971566238502599047465, 861202520619200468571262, 141168213952426513219235, 761533538167836621640813, 911186417203478933230135, 36928694925337009805788, 230072117350701625342835, 820223919089225629056191, 911020546702044376087988, 849020457496167242598412, 882518417708683987122389, 35539910784847726099663, 34971790619969618392490, 34367749852604302650111, 216296975010747382034908, 7312810382002669780783, 1112239642501128112255867, 941230056464293906917764, 2832933339498661716648, 858342512184360703791377, 219064112804499346246157, 870855824150434024333021, 374181093976067536176973, 110222524876003875859435, 636242578948085333000639, 461486700315186705043790, 126424277811148072891494, 91201986592250733201024, 611033489841383511309885, 246600185462570797380174, 706953837624875915171105, 768395971919422427593125, 29415247136514952476282, 982353168725950326081506, 517702072330158814149010, 601238134947397025975394, 1112455495174637176694588, 501510138493174314333923, 460556330728629505790029, 508195514525697933094693, 445037918570136867993549, 779353938767553193402114, 82957263167219253909265, 865865511336975963281896, 410475454692592625899872, 419599675318536955132816, 499757014239735734629555, 861914989644213727415384, 144461875693133662036241, 165189999297200875020129, 897477572830486575391319, 1063206417387479541953114, 1149634006349244095071716, 1134478760345590234540183, 1145740479477909665474615, 263425781243325014792506, 129319537957895977716096, 282871712135789691578604, 93021336131979548924463, 393006068269797994407746, 1062726005864400973887402, 64029161874534037989795, 1152475525769237080141501, 1106160021140703103638716, 329242502958428067076896, 1055524299804461203765503, 1085118173487221152987857, 1298691963852500420328014, 13414918024453663360352, 1242219850968525189811325, 276302474211193433627849, 58312617141731994001157, 259906326872679795375068, 1202656253766287074156523, 872502863008506045028539, 773726216655047826386763, 251318358578876751857850, 23277025994548982925109, 1011150228514175790359187, 13399424829046769216790, 41617034441035694058685, 711948989434267295478735, 3774655562570755492051, 1102308719223873821649138, 342528662004130561620691, 1143417940777135966011483, 56735996521180767475716, 897296762363778892660401, 228529136744341414, 422500304385780462778281, 718852096133752398675041, 29621320571186814642552, 1482294227290149162890247, 413801225004221802958981, 1358841824156453684292842, 1107805342583904713499, 1099917289644581512753266, 835223776640787016464480, 151977595559228712516665, 255367433706369745840536, 1087915435955382036861932, 802551271649264763589412, 25228310621988142503493, 693921555931999178413295, 505566428792391599523739, 27197281416287858720707, 788642487997880439176298, 602484785000571395994520, 703344430333453310912169, 76735151145672546257453, 69417215218560882274534, 237578234454709587017826, 54299965033025101030090, 40806965574849070241836, 390809913544023647569289, 1045256506474780901471045, 181650836358026531296, 1155238336406190941179312, 2901068923960671564192, 409144627434702267710155, 424814415959554405502152, 417648936785294047261562, 454621597952169050221393, 221390854331959054282, 693712930968705880939240, 1143062296442505615658870, 682352222595800219560910, 672431621404397702926961, 1127862197614024097664300, 909532533767871021611512, 402058933314563795259402, 1042828255657457924317084, 147748644697642471275, 458238889228814444150485, 5238706631363905897780, 883708803302169031158727, 541834006756316355020003, 601910836305930335161280, 954494004272629429789848, 15245381272468280720628, 18348955742452960230321, 550407977498811244286756, 478794848788155185509105, 455432425974172227942797, 881579123095406451952195, 329202707615340129475059, 24127091957330434942220, 279724024541940822311322, 216702164031867819531360, 354532217969439867286448, 33702014815332147405116, 904307619605783609039699, 871060485874013333932658, 539407805008235519491318, 915052217245690925808584, 601209121651668410083981, 22303908072738623413504, 62569128526239117065264, 1416662245324142197828036, 1419196022193039966833853, 1379670756712044230192054, 28229612757070579335833, 80119582980072590897035, 1376748298762241502532969, 104128687284367493969705, 3521695324622986020148, 1362880835496432547429766, 1500092292660987349962226, 230286888326208351388339, 1344604991393546863032459, 1370406314470218920836838, 622997803379359165794, 1390498907842042087614563, 133139759301322659274453, 3393597104918984369423, 1476973352202756507553469, 1424905814183441516545732, 1395380536863956014831460, 134564249856888203594124, 1224248885207856086924, 44906030099401241998733, 1575736497402507716129680, 72013466068912550060580, 1534587145054733430981741, 56391783883237637998, 1677936431412038534134714, 1702944128206056026478224, 1579527087514221893703504, 1611787165053815719027353, 1266733325850479280808750, 305568498900779222467, 112211943527450163583327, 1116361192768151543306087, 1052265679931005525310362, 20283442550567917519886, 1073062397143475323125165, 61145470222269154558964, 1160346211045651615775995, 1238855071225827843209684, 1514320010515895718057294, 54387078345328334852122, 98368044915562501641, 1266308164051314441271026, 3797552086045103418012, 28535370799329807192473, 1373311117508537936062356, 1194683960461905404644021, 1361953598446535477119998, 92733083568307600639623, 77442373187118662089551, 83696486005722184193341, 1071826230951931317715140, 1302489960509692897665172, 535558866282679599341, 1187104888631035536344883, 1259337226365991229883554, 913070063222012047162847, 323601040616583765260, 158537698967393454805979, 1138214855909020137535036, 1173153727784588594578941, 65023488543193499797, 71222578198403262434107, 1326895489659702035576763, 1352844131659243854062559, 21265843379597959193, 108130386512385506677852, 63851321023317609882, 1264793571464124878040054, 1385576398510250774227437, 3088094840933720983, 1081941104042219856320593, 1270813478642620509491812, 1081870014735422016480273, 182810804500020831851642, 1024207510539406237655850, 89389468549370336324426, 1225803815894459749462923, 536676489986179622374, 1368631950253769501014961, 1509633607885959567845, 173258598135862412769787, 1281989881143570108099339, 335099936513489210907370, 1628577087574578966966241, 11562279600568558121339, 1308905572288817000577424, 1087151066445895984159754, 33855107519882837057, 1210699754768637439665352, 363196508733606634244292, 1649229676745700195373229, 2410803585885683567125, 3776817484817410960851, 330076369422245830331341, 297156912561082561330464, 1034324924389348161571836, 135179186752398306031537, 401000233024565043791421, 1161568347673114217907030, 1614214153600014642729810, 19922690814466573952702, 472283490719991333765579, 402135801472052276052048, 994331176857449552590345, 23052762859325968621841, 366791659365595280785762, 10751469282946710315503, 308655449020559890300563, 324421128237052485417955, 1734791962770726656158818, 1600607395439078755640, 548170069554775174221, 365783517353565091622507, 800216090434961301082200, 1162543787484834372065989, 313332182050999638601510, 60013741883139377944, 196982478731434494884955, 10690995427948652615, 1281888402990478657065904, 276158281512213805282371, 978324951579312718348290, 1156370505318008866618943, 253475886454287168799045, 251217763621112345494048, 264297657470616776143314, 927056496220859636121632, 42955135112744558096, 201783028469253353137871, 1434159339776855883838067, 248184210960480403923079, 319223720279118976334099, 225493687868388509675414, 85253246395789988217, 1216388968755945781738608, 1260391659171585848532465, 1178157857477447908226152, 120976643639871125760, 273970200677084926108144, 263753154918991736381861, 670893696729797987731637, 1356102879069956335374988, 340485105320226471431939, 506826271300698334232, 1235985427759721550378217, 1184334116367877331944755, 952842125798159026019046, 4259279747114808433033, 1171076888481212160648110, 1262214175828672059499094, 1541965985241867526821557, 3360650113832487675607, 1337591877550739429001245, 240798937333874803979075, 1228984081709360648103349, 318064097541303321376688, 1335942590721126354490708, 1249237760121254720117997, 463483811554092948874, 1257011653556881207397384, 1238216925346437741218977, 1051473081105716648275681, 513347004631921697789702, 964532730216434884122025, 5793296677720975323847, 446241533180090552982393, 1382543980783628739180820, 1407339613667505935456412, 45676847768655929493341, 3218874052211602039250, 1570667031035259822242132, 309695618460072931268393, 9519841753734606305545, 1044781395222375478047843, 1678746683932071191120349, 1157363837941044932292319, 471424329654948576301089, 348977092704962878857093, 371079806061790489349084, 1604637358510658526881653, 1073148182419241597071739, 1085512599162881288477975, 6289678698365140798602, 1016492701296726796884232, 752943221773151631100867, 805138680542092024198910, 8874871681822625737596, 317479135130085126139439, 6726042092162973718349, 1741107072706097241679963, 1187066265997010233274379, 1416358072102632362301445, 739978583059859350047611, 333325500173745504702426, 1610139892296617536874827, 412906411660786597326927, 21829260629000631921970, 1524995270883000523099334, 1402731528885024665788267, 1547085714808224957242613, 1481239755961190743569451, 1519684174359392985556698, 1519520098961760657433919, 765648293728184747454694, 55376178841201842415884, 606758543403312460846708, 1615799853236094262036407, 1397125882297597367224268, 604989402099956973148400, 1609787242218202466742912, 69042404537232797654251, 1456352467077701246003603, 1484284638450339125949201, 1277709372146609039408975, 1049441413339246402753329, 970811969077596017973121, 10342938870395007152601, 1571202256855786942629013, 1158195922672812769811311, 100528548708864424232449, 554183790348104268461622, 18806012904021444836674, 1078630827767501382635128, 1050063396443304404423902, 170981508035144916117947, 45641808562808438903112, 119481748422166949469085, 106741513587524123890850, 1092894237275762713434672, 1047866090251847151508232, 66802584866298145814308, 753167031741801527837982, 447523816651381299387265, 434228001386282067315219, 6707639037020838450, 310250245487590242205520, 731961652933269023517093, 16104139871342308100569, 908240829811727091527, 914494191535723043146288, 397889374873225775578193, 1311483483719248109033171, 1102897411563393902686391]

private def directSupportCoeff (j : Fin 708) (i : Fin 3) : ℤ :=
  let word := supportWords[j.val/16]! >>> (86*(j.val%16))
  (((word >>> (2+28*i.val)) % (2^28)):ℤ)-100000000

private def directSupportUpper (j : Fin 708) (i : Fin 3) : ℕ :=
  (directSupportCaps[j.val]! >>> (27*i.val)) % (2^27)

private abbrev directSupportValid (j : Fin 708) : Prop :=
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

private theorem supportThrough704 : ∀ j : Fin 64,directSupportValid (supportIndex 640 (by decide) j) := by
  decide +kernel

private theorem supportThrough708 : ∀ j : Fin 4,directSupportValid (supportIndex 704 (by decide) j) := by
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
  by_cases h704 : j.val<704
  · let offset : Fin 64 := ⟨j.val-640,by omega⟩
    have atIndex : supportIndex 640 (by decide) offset=j := by
      apply Fin.ext
      change 640+(j.val-640)=j.val
      omega
    have valid := supportThrough704 offset
    rwa [atIndex] at valid
  by_cases h708 : j.val<708
  · let offset : Fin 4 := ⟨j.val-704,by omega⟩
    have atIndex : supportIndex 704 (by decide) offset=j := by
      apply Fin.ext
      change 704+(j.val-704)=j.val
      omega
    have valid := supportThrough708 offset
    rwa [atIndex] at valid
  omega

private def packedTree0 : ClippedChartTree 708 51 4 :=
  .split 2 true
  (.leaf (decodeClippedLeaf 16 3356853814172338355151981666667549680634223393806450545066221940030133426673661868839483066200477082342286938822650955961589362799197997514437427509828127960601129980505885470148826128103459179300596744790612159882225249616434006091012122843189377 (-104873769211559401842273/27125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3352294298834543532604514420442750711927228562494909487794105399227675588106902912252597013196158109361188062748880619207670831282258672162659790820443097483148569349729282078825996449386711558811151554927124772170925400363740193203071208440836225 (-20946264183517265134863/5425000000000000000000:ℚ) true))

private theorem packedTree0OK : packedTree0.checkList model ((((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 false false)=true := by
  decide +kernel

private def packedTree1 : ClippedChartTree 708 51 4 :=
  .split 0 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2778412756686787433920512966669078753603222501591705646270993081372484646090738931713258075519654078390623922995463292062685719357221842170726477134699798778619174441661128799820914229727198462164312715787998262430431986035891832485882793127387267 (-372463878527788159552119/108500000000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3357902802239742242940695354037134641387511921799924605919134723553807760474747427960493695046214016177510368518150927495080784346906917905291261634883541680771471369071927990091069110350929230687877989063862671632366748432677795140528312833884422 (-104906539818288755410803/27125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3357413771103111817050438649740748837771613392392028695236142376271904581690946476938957482683712419693913211205683069277430579676123391285269036848337968833707591091461180298035171585309754986872664756409849096400538197641875588699768986756530438 (-52445630803569436869591/13562500000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3357713336860895468227066764244966066831176202586702425441075409399839707512522891104536557309321888349270408558036011780238840395035107668482997222750383669977357399194103382548783955859925905927895650011477694927702937822495778073147267685310594 (-6556288800084178534527/1695312500000000000000:ℚ) true))

private theorem packedTree1OK : packedTree1.checkList model (((((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 false true).bisect 2 true false)=true := by
  decide +kernel

private def packedTree2 : ClippedChartTree 708 51 4 :=
  .leaf (decodeClippedLeaf 16 3357851620019583385790799185346462635970287419616012684797336672987966078756230617321537110368965197682123608656166887824731161349503760872747181357109550550128823532927953604935879595971681022261124012920300467732046339238251647333847465733472386 (-52452470892604626018813/13562500000000000000000:ℚ) true)

private theorem packedTree2OK : packedTree2.checkList model (((((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 false true).bisect 2 true true)=true := by
  decide +kernel

private def packedTree3 : ClippedChartTree 708 51 4 :=
  .split 2 true packedTree1 packedTree2

private theorem packedTree3OK : packedTree3.checkList model ((((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree1OK,packedTree2OK⟩

private def packedTree4 : ClippedChartTree 708 51 4 :=
  .split 0 false packedTree0 packedTree3

private theorem packedTree4OK : packedTree4.checkList model (((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree0OK,packedTree3OK⟩

private def packedTree5 : ClippedChartTree 708 51 4 :=
  .split 2 true
  (.leaf (decodeClippedLeaf 16 3356863868287850562575301202130022055181556342015445554562871901448582492085208135409692646361667500662895588621679274190960419104857858880766077778414515573653212881814455316376984286212466230825747495970720376098358189062172750082453821872926849 (-419496338881052196146731/108500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3352157943148777260607454731096533573838135486628350907717442380275911698059039979885984362827060479589132866839709146652303323856922037360720648159785818003353098769467379330700710250941524751975738301467463191896884797741585742934380767830642817 (-104727063610661154572457/27125000000000000000000:ℚ) true))

private theorem packedTree5OK : packedTree5.checkList model ((((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 false true).bisect 0 false false)=true := by
  decide +kernel

private def packedTree6 : ClippedChartTree 708 51 4 :=
  .split 0 true
  (.split 1 false
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3357893269062857841196332583056644440494045685783876738882676144226118709121110206081053588429079970545359957210177910490567916273916410401286018247329260119253309664890721851529155893595368938927149745707787179253456074630136025161922372738302214 (-104906242069111511872713/27125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3357847712979876707397547401517510503808384019134105435764085274990924772300882000453781883113411061441978883041810778821547932240120006808780718373288871911080641948188390969402094145432391673466529180499294534072588770932910784153365741067124997 (-52452409569207099890271/13562500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3342593327618095517256096891361047778894327625874600689781031859517196006764637265365298334509280085064201933646998159468268235779800401362620680674171688848251790033939631431465136364125153907613570788807713824853482834422506182292346585462333569 (-52214124414772295058273/13562500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3357823697709145693056713604645067343087277908894789068569636521635899205077092012985465437304465911718844303484183860012380336817737395900769016225145121315774113518204877015705927591827617637915607293516686058240920581492595345919334927379755138 (-104904070058035429442991/27125000000000000000000:ℚ) true))

private theorem packedTree6OK : packedTree6.checkList model (((((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 false true).bisect 0 false true).bisect 2 true false)=true := by
  decide +kernel

private def packedTree7 : ClippedChartTree 708 51 4 :=
  .leaf (decodeClippedLeaf 16 3357304790742224755062294202098956759559032558447399500187805994881910133129944960966591049291831638329039560092097505848425904499518961865593394993159133128142096892709397526278560419612101070454264450726263185747926356965048029202948910378991879 (-104887856197945346752767/27125000000000000000000:ℚ) true)

private theorem packedTree7OK : packedTree7.checkList model (((((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 false true).bisect 0 false true).bisect 2 true true)=true := by
  decide +kernel

private def packedTree8 : ClippedChartTree 708 51 4 :=
  .split 2 true packedTree6 packedTree7

private theorem packedTree8OK : packedTree8.checkList model ((((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 false true).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree6OK,packedTree7OK⟩

private def packedTree9 : ClippedChartTree 708 51 4 :=
  .split 0 false packedTree5 packedTree8

private theorem packedTree9OK : packedTree9.checkList model (((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree5OK,packedTree8OK⟩

private def packedTree10 : ClippedChartTree 708 51 4 :=
  .split 1 false packedTree4 packedTree9

private theorem packedTree10OK : packedTree10.checkList model ((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree4OK,packedTree9OK⟩

private def packedTree11 : ClippedChartTree 708 51 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 3347749213496731662860664226264557444428874274265560458016578134914071339380615230129783822854527004111713049796981779927806375620626162242421991267538966830443004018662365869844531828817521347432083815796311691346981834638812866422153729076969729 (-104589326367238324974987/27125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3347749213496731662860664226264557444428874274265560458016578134914071339380615230129783822854527004111713049796981779927806375620626162242421991267538966830443004018662366034406782809524590949124940671768515823468406088427596334166259737397903617 (-104589325616651752331121/27125000000000000000000:ℚ) true))

private theorem packedTree11OK : packedTree11.checkList model ((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 2 false true)=true := by
  decide +kernel

private def packedTree12 : ClippedChartTree 708 51 4 :=
  .split 2 false packedTree10 packedTree11

private theorem packedTree12OK : packedTree12.checkList model (((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree10OK,packedTree11OK⟩

private def packedTree13 : ClippedChartTree 708 51 4 :=
  .split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3357456175507395979602736274942295604163241468756302203034208514525695051674971697503628090543557692061727949149317091934226867271530459757615053760290580859969783234223195440301207266633048856074138716865231594283153615176654396289254280830472320 (-655578683986960433481/169531250000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3357470918070556229194697691237672384004167194004129938441389203285894873305973301030840839073355780613695038465321516900348664698009395009176824079400037717792942318727520086503299537482930453036918991572046164285445196182934316775304328913862784 (-20978609479375109603607/5425000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3338797352026727149459443196871633330896186557697316152008489949125684433015606720011277841059872179801982305002130569870384551283575873421379937662769724348314611270460966859702573819205787644195195688463024267306802671679012438830370905394679936 (-834477242970581348829/217000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3339640803758624215630659332998555278254998115389930295304421516106268846303176570156131564988888126635081054975941413323266442706014090037065021853394937167252878372781584664239596298098292450562344908533675009562052535747244288700255256168448266 (-13042000645904062403979/3390625000000000000000:ℚ) true)))

private theorem packedTree13OK : packedTree13.checkList model (((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false true)=true := by
  decide +kernel

private def packedTree14 : ClippedChartTree 708 51 4 :=
  .split 0 false packedTree12 packedTree13

private theorem packedTree14OK : packedTree14.checkList model ((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree12OK,packedTree13OK⟩

private def packedTree15 : ClippedChartTree 708 51 4 :=
  .split 0 false
  (.leaf (decodeClippedLeaf 16 3345549810611136554611153878967140405034847538419749914560166120126571117141782787620081841810933672765527817004713967704338499729629383404566577628698293107119629532552476380621934819036995311269457871002946377067662720103621350210107847993540865 (-2613015323709609850947/678125000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3339136847730314112543203526206118189016128841872777350251463887005605165877832082084346122461998389187063602300566294269243114174393679877303674779535097901384867592270808793248000310348820699131324009033762624413800762436813657397151080884027658 (-52160131250487488677359/13562500000000000000000:ℚ) true))

private theorem packedTree15OK : packedTree15.checkList model ((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 1 true false).bisect 0 true false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree16 : ClippedChartTree 708 51 4 :=
  .split 2 true packedTree14 packedTree15

private theorem packedTree16OK : packedTree16.checkList model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 1 true false).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree14OK,packedTree15OK⟩

private def packedTree17 : ClippedChartTree 708 51 4 :=
  .split 2 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3357854016337270240586761992116934171579371967819500964415745594257271345013246568033968582650642915607336411519291654097961836721996336009589144108773591443146065922653301686920212423157085505289820799886795960351922400689715434456760451329654914 (-104905017811666741386741/27125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3350637635858080074586299271630851798209056476073235363781356838486022092049762911592216580990090515571315137832398520986095643206997829305921974714402922389637938890516465853692769741924567588539300846967243854770637390596183584360566012093501570 (-52339782813028149478089/13562500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3342846816354270192470763083187186741770978831160246633213846820860005059771454649728885752754478407805629513730890398948219311406210433847118350135869992686257626472928512116841546636340316076925579177112826315137616709965812356677145698690998402 (-208872333515292050939283/54250000000000000000000:ℚ) true))

private theorem packedTree17OK : packedTree17.checkList model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 1 true false).bisect 0 true true)=true := by
  decide +kernel

private def packedTree18 : ClippedChartTree 708 51 4 :=
  .split 0 true packedTree16 packedTree17

private theorem packedTree18OK : packedTree18.checkList model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree16OK,packedTree17OK⟩

private def packedTree19 : ClippedChartTree 708 51 4 :=
  .split 0 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3355667610870432783352635780606323922849824657530609023581610809905979387568798217932776059735126786009818844446308289090335643599026670411914251070503090057314151931463821928877933555250449562676349732668546548798776124148024149159145266881360142 (-209673420694718103580461/54250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3344644419276422064150103349734516047728643995228198333589930131923914154825835182718922098049993992936925440855834775167669071889253481614068221827494325401053882507335793399064209673911663734478757008677831748498227218121159456229404037484380430 (-104492328598792626022659/27125000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3345366049510261109784723429221220581005046023498726539682106435285065238601515009729087661633717897400397634119313927844898079968781401196752788107565152038112219187709404631401696237499377872212556027392592853701669681373601427346641606514286722 (-26128717809873035107293/6781250000000000000000:ℚ) true))

private theorem packedTree19OK : packedTree19.checkList model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree20 : ClippedChartTree 708 51 4 :=
  .split 1 true packedTree18 packedTree19

private theorem packedTree20OK : packedTree20.checkList model (((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 1 true false).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree18OK,packedTree19OK⟩

private def packedTree21 : ClippedChartTree 708 51 4 :=
  .leaf (decodeClippedLeaf 16 3338174257334292817752449096724385757636116904371313443031142753493838950766534396718990198194623344077146144590609442208809787111514890067100820227797875955146562540232109486162089135253973075589067078742756204024194506811012292100532323522605186 (-834321506714784381627/217000000000000000000:ℚ) true)

private theorem packedTree21OK : packedTree21.checkList model (((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 1 true false).bisect 0 true true)=true := by
  decide +kernel

private def packedTree22 : ClippedChartTree 708 51 4 :=
  .split 0 true packedTree20 packedTree21

private theorem packedTree22OK : packedTree22.checkList model ((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree20OK,packedTree21OK⟩

private def packedTree23 : ClippedChartTree 708 51 4 :=
  .leaf (decodeClippedLeaf 16 3325305302042011154097001368615591412251675558348527990922428474484407898659060251700524393049667788778200497809620191978169819265472038657776307453164453290249141079954056067524341218447618288421954438861099248790791193873179667735711889045668118 (-25972034993482655073483/6781250000000000000000:ℚ) true)

private theorem packedTree23OK : packedTree23.checkList model ((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree24 : ClippedChartTree 708 51 4 :=
  .split 1 true packedTree22 packedTree23

private theorem packedTree24OK : packedTree24.checkList model (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree22OK,packedTree23OK⟩

private def packedTree25 : ClippedChartTree 708 51 4 :=
  .leaf (decodeClippedLeaf 16 3357814138485330032664351393046753005161545411590495894067135950004916997276491758711564775029330872935768256975750780554467880687781516947124553827211672042686064051932191511949458722642159061180473140948723377008256615947288365676034385563173142 (-3278242899955359045189/847656250000000000000:ℚ) true)

private theorem packedTree25OK : packedTree25.checkList model (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 2 false true)=true := by
  decide +kernel

private def packedTree26 : ClippedChartTree 708 51 4 :=
  .split 2 false packedTree24 packedTree25

private theorem packedTree26OK : packedTree26.checkList model ((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree24OK,packedTree25OK⟩

private def packedTree27 : ClippedChartTree 708 51 4 :=
  .leaf (decodeClippedLeaf 16 3317651593584977035261072904936349522635981795278929782273511567310366161152827846261997508551834633172726762294824107197685677859646884070711716764327097759120106945033769750631204274108437467164131767268868604595827837439264471359484752166207766 (-5182451281891092756069/1356250000000000000000:ℚ) true)

private theorem packedTree27OK : packedTree27.checkList model ((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree28 : ClippedChartTree 708 51 4 :=
  .split 2 true packedTree26 packedTree27

private theorem packedTree28OK : packedTree28.checkList model (((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree26OK,packedTree27OK⟩

private def packedTree29 : ClippedChartTree 708 51 4 :=
  .split 2 true
  (.split 1 false
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3355540449751443375429518413092190770408255508027582361730142989404479146375821991612309304855186802073720479518872383633477797386235776187158721524837194555634347781990117118233868356217681661776979388028800968278233110222697794782161439061000462 (-104832739733647945078299/27125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3356067327079366792361354500454094517327917681112593908220560239636189255670239649780876903734803037805257978675756404685826286471694526508662614777549476927548332326204996767981234036760380534929762294618038262215500382015914220773853977317789825 (-104849196884191943278377/27125000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3352264370910389136975859844499598667267788880616626990830138170899132773595550519343426914552600437735609070599352001222868502209068468170618271329886098708520129760778416216958750319920006486693340896372576264117819212534904112480491525135221012 (-3272824607041100171883/847656250000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3341446116572463486667965785502541440894573210771671049771182640227573038732055357988466082029956567378965331799178964672412613471721277254672018302940451182787322616604101433678004197917527973095248564677629691958260911269224453346305405171876116 (-26098101963837275271309/6781250000000000000000:ℚ) true))

private theorem packedTree29OK : packedTree29.checkList model ((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false true).bisect 2 false false).bisect 1 true false).bisect 0 true false)=true := by
  decide +kernel

private def packedTree30 : ClippedChartTree 708 51 4 :=
  .leaf (decodeClippedLeaf 16 3312741356316170685980264152114214952003349781060127124768658228233650806495631363501197729659581796315648655991643002490646318273410544526817264633195366172975410400028038714913538067081539596197416895642742751564470810133747106919636092283719810 (-103495623321339412907403/27125000000000000000000:ℚ) true)

private theorem packedTree30OK : packedTree30.checkList model ((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false true).bisect 2 false false).bisect 1 true false).bisect 0 true true)=true := by
  decide +kernel

private def packedTree31 : ClippedChartTree 708 51 4 :=
  .split 0 true packedTree29 packedTree30

private theorem packedTree31OK : packedTree31.checkList model (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false true).bisect 2 false false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree29OK,packedTree30OK⟩

private def packedTree32 : ClippedChartTree 708 51 4 :=
  .leaf (decodeClippedLeaf 16 3323274344661639870659467734022216145346178363669677501789295993864664160181107038968528463432025277673457407027731186765874779404937526885051553843893245042731046210343363052328766010512018929256729690816785019826895188292779619750120072098955542 (-259561722670322310387/67812500000000000000:ℚ) true)

private theorem packedTree32OK : packedTree32.checkList model (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false true).bisect 2 false false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree33 : ClippedChartTree 708 51 4 :=
  .split 1 true packedTree31 packedTree32

private theorem packedTree33OK : packedTree33.checkList model ((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false true).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree31OK,packedTree32OK⟩

private def packedTree34 : ClippedChartTree 708 51 4 :=
  .split 2 true
  (.split 0 true
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 3356849594569454958685366598158323913848983240690644200832558292409956894008694450346923457912263556100415355967119768178618225012658868482449535310472662036003446948991626437880560402891449382113531863084538553240788150607270354645080384806928660 (-26218409335478784036099/6781250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3345500581910830638520901119225573492204917058543123131771436933192822328960546346727091171645618977486497150404571134323901490610360734030129378198391389360603005164923789579139566720287196934725328679023449502114590535487605462192366209271677204 (-104519076058958462169963/27125000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3309571184298101591501065930006116877980860446046306575698217031991913696620914402432278255163816700839791526063548628582776625132755272279987710508515411341005551935283412786767118907420235224764147867599262741862126965541599893472786057121026178 (-1489535780453926746433/387500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3074555869546270107250386470692150583009498822982303083677685871308724504401527786499442162530923939682967365602445764844295156783467580610900088621183836866690451470462843742730182116339658899859486825243579375263946550650447271298630328103813398 (-104498570838139467298721/27125000000000000000000:ℚ) true))

private theorem packedTree34OK : packedTree34.checkList model (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false true).bisect 2 false true).bisect 1 true false)=true := by
  decide +kernel

private def packedTree35 : ClippedChartTree 708 51 4 :=
  .split 2 true
  (.leaf (decodeClippedLeaf 16 3116135367513610123945719049306065840026278069268763453249178610977639704147705445341993928789688954379696738055911152831575641995519942826577219817717946899290358653758770154935807322273160036806047797271556888938967523067312004786548684001460502 (-29814986613634482691761/7750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2695312001690669191916678263139531802313668685803227858903528406397435066004588491809755766070443084205272818129087834068296331592311987259647327888610997059500264862488958191387052872788920458287188998961131259333828626063189489179284622786511126 (-104819975231960882231843/27125000000000000000000:ℚ) true))

private theorem packedTree35OK : packedTree35.checkList model (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false true).bisect 2 false true).bisect 1 true true)=true := by
  decide +kernel

private def packedTree36 : ClippedChartTree 708 51 4 :=
  .split 1 true packedTree34 packedTree35

private theorem packedTree36OK : packedTree36.checkList model ((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false true).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree34OK,packedTree35OK⟩

private def packedTree37 : ClippedChartTree 708 51 4 :=
  .split 2 false packedTree33 packedTree36

private theorem packedTree37OK : packedTree37.checkList model (((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree33OK,packedTree36OK⟩

private def packedTree38 : ClippedChartTree 708 51 4 :=
  .split 1 false packedTree28 packedTree37

private theorem packedTree38OK : packedTree38.checkList model ((tailRatioRanges (1:ℚ)).bisect 0 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree28OK,packedTree37OK⟩

private def packedTree39 : ClippedChartTree 708 51 4 :=
  .split 2 true
  (.split 0 false
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 3356427373811810948674003946809517740614631667976437369582385716072196946988159998938061616665943417368726741036130954954645092987235648006391129551600641983268890450778040430131522811257780238284271628116158728985554250219735398697723624511459456 (-52430223952212440499537/13562500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3343494837960034471106668481029663711712143870499175678735298682780017737961661582466659770187904772587202712437855395842923612505067730428191943478260562904190829507857154107230314168960785263501024953384779145616306232807822683414889124575834240 (-104456410984038266196297/27125000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3348593498730432388131037462718243894271812902740796542236814622969080232374298228837556233347104143617786622510932305300610213435775406894400964205674160686846728373865224307093094537843240322638840157725560688214464340101547639578610529827897473 (-104615705321374374893103/27125000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3293500123449880141141744709570017850457776996874134275264661429559201200000997393357261038661268898403113870599148541405266820103468287885259772851494990298598080770897685139614387565174638531340708272477406728176035962456519346963878892330017047 (-102894492846148040238273/27125000000000000000000:ℚ) true))

private theorem packedTree39OK : packedTree39.checkList model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false)=true := by
  decide +kernel

private def packedTree40 : ClippedChartTree 708 51 4 :=
  .leaf (decodeClippedLeaf 16 3317897502664120509104731850579474634674516125042524670331994484433994596977388912340919074525902191125742048065959619994409704679125772721099597135821637765736220903427128770506087086818584783033704236416576465615291682440556080435425836611748119 (-103656708082093400184771/27125000000000000000000:ℚ) true)

private theorem packedTree40OK : packedTree40.checkList model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree41 : ClippedChartTree 708 51 4 :=
  .split 1 true packedTree39 packedTree40

private theorem packedTree41OK : packedTree41.checkList model (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 false false).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree39OK,packedTree40OK⟩

private def packedTree42 : ClippedChartTree 708 51 4 :=
  .leaf (decodeClippedLeaf 16 3329459292705175699263735284328782449156220903828273530728989653080915774865159795678380240378070578199659522550462760175997659066630224517758890142839350447138776758900161274300736441770412067690073717853101473146708411843635091400415586797568283 (-104017917699409080777027/27125000000000000000000:ℚ) true)

private theorem packedTree42OK : packedTree42.checkList model (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 false false).bisect 0 true true)=true := by
  decide +kernel

private def packedTree43 : ClippedChartTree 708 51 4 :=
  .split 0 true packedTree41 packedTree42

private theorem packedTree43OK : packedTree43.checkList model ((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree41OK,packedTree42OK⟩

private def packedTree44 : ClippedChartTree 708 51 4 :=
  .split 2 true
  (.leaf (decodeClippedLeaf 16 3346450956296036286380671140828986015869289545963008532596093999495966533995749450797878177255494575091374935150755778679279659994958407174733394691574611036581699236152369188136723401094272991735416250916536132812214706878313278021618222651228447 (-104548768376524497607773/27125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3113232827715453931077516752724159891968840401227725645940665654667928042542390043059539945680123163248405488772192325872572020105590852061150173163073573302012792307256651181196400310228882261816034951125684665286754794571753133825754643701252383 (-104528948893975154082271/27125000000000000000000:ℚ) true))

private theorem packedTree44OK : packedTree44.checkList model (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 false true).bisect 0 true false)=true := by
  decide +kernel

private def packedTree45 : ClippedChartTree 708 51 4 :=
  .leaf (decodeClippedLeaf 16 3314772313696541971682804349936153213004261314937949886299222186719689187386680001953368849826301876271986419034653260804808364568756706581560292477039522850364981688184015753461303194943124724785762592806880061205311555073569912286658067426877568 (-104337050014114314767221/27125000000000000000000:ℚ) true)

private theorem packedTree45OK : packedTree45.checkList model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 0 false false)=true := by
  decide +kernel

private def packedTree46 : ClippedChartTree 708 51 4 :=
  .split 1 true
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 2457565171292113139348244874886159504967871717137526427339924410534033807205544437832191682943200351302029267559758990511363777951304400780492398320014112633627839023173250005333941678265965273893413032481031262093345141508109921801379660163555617 (-52380886488102306484671/13562500000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2929958986785878373826927240476865432148030175975938886971440576484651283315107154926825186559424705285484283726032923204726426986411517197046922460224767073043929150134338897831821376455906465379454423671552494605611151960515542238706145936572545 (-742834631605865597619/193750000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2274182297907786876850542889162569748653376634590650174766609770666439968224268059157022527975823152924769933626127758342460910990205070687839201305389508234550655883875103508949961368199530169888452886505695503205085228146224057888167676843237665 (-1195692734644026117831/310000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 1869864872499361321513699207115244235263491005836768528383974194768721996184521990706330811877247542942844476064724723716749753141234814908598107860552923030148535769971942636877464618971473342884240724474697653091255932629094408216280784555995265 (-41248989497778562004369/10850000000000000000000:ℚ) true))

private theorem packedTree46OK : packedTree46.checkList model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 0 false true)=true := by
  decide +kernel

private def packedTree47 : ClippedChartTree 708 51 4 :=
  .split 0 false packedTree45 packedTree46

private theorem packedTree47OK : packedTree47.checkList model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 false true).bisect 0 true true).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree45OK,packedTree46OK⟩

private def packedTree48 : ClippedChartTree 708 51 4 :=
  .split 1 true
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 2741134258263311721380679705897819488857239349706430236071461973942402554183282674928506745738804683202662634803880625577864784588157680429757033268323313312928819490079160748737357341139621337865077566182386922064813437867516802114267813136122139 (-1498392843242795273351/387500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2233340865787985675269218795809733996554661603196242568345760143909373205692087712254627122218896719620543935906609095298016762200626215202607027061693127761214509621329866335236415579673074434860290677183531522275274638997829778595610790916866331 (-103003801482084524132511/27125000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1619828578937830882852129433462834487709490206887025290899869461056089016615464500239821372566471023796832931591751557851108062325172139603128411403511680355690920160272293647068284433774508105120631292417142912181235387538509929658554800138924162 (-25491713416805201638921/6781250000000000000000:ℚ) true))

private theorem packedTree48OK : packedTree48.checkList model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 false true).bisect 0 true true).bisect 2 true true)=true := by
  decide +kernel

private def packedTree49 : ClippedChartTree 708 51 4 :=
  .split 2 true packedTree47 packedTree48

private theorem packedTree49OK : packedTree49.checkList model (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 false true).bisect 0 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree47OK,packedTree48OK⟩

private def packedTree50 : ClippedChartTree 708 51 4 :=
  .split 0 true packedTree44 packedTree49

private theorem packedTree50OK : packedTree50.checkList model ((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree44OK,packedTree49OK⟩

private def packedTree51 : ClippedChartTree 708 51 4 :=
  .split 2 false packedTree43 packedTree50

private theorem packedTree51OK : packedTree51.checkList model (((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree43OK,packedTree50OK⟩

private def packedTree52 : ClippedChartTree 708 51 4 :=
  .split 0 false
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 3353589769013581375643739169313695741864662365125181459047848034346741765046197878667759669968878231814867908416124346167225372745896534858873792352263118525851134488513063937307716399028555220398249647064528803379302654219050938342428935366983961 (-104771794870005678090447/27125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3342705433610748222891449232002738235319661987323336303279908008956299670105830572520431607632613292608095779826007118744713412703166166966891109822086160766870768745175719281980060178979946118022283897936853448837887102891548192778792442351083801 (-41772699111155862193671/10850000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3330960090844269657682369362036315835768537473581499799870009148453964228872531971993446484442409027951056326637936604926366908069436654707385036099771522388109901954567997397720304964694783515611920309028887786283306669902957857889299048362717313 (-13008100713704920813509/3390625000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3006623675273041246012062504407969495155108869638183996022952253450797599555027731887981119841210805706568514731533665937731045138131241368205697135150365945486498444376244454104147859253690711650763391108382445997974877832904372111088620039991578 (-7473048406084065996167/1937500000000000000000:ℚ) true)))

private theorem packedTree52OK : packedTree52.checkList model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false false)=true := by
  decide +kernel

private def packedTree53 : ClippedChartTree 708 51 4 :=
  .split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3059515042974860368927010820400479632335537941394229408278530382814525091722784082783802800635439528054881237579214369255591642105946806879499009409617656945608408802551190577500584054371204597855450395111476385755213887446017257557733263561539882 (-52400287237555036837639/13562500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2734497734570468766541985406194845404213046706944609923577185096580492897799591716996759985594383132158526311566891346260212384809359250880352190376349088445785401539283835970299964328332646738906002640435593695551408977133115063639330423042294059 (-10471196476725381698379/2712500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2973256540346940208303744946004963068078184772608811599864471709683671691994660409723086057564101958322360356493491777378472215055006986581313835029742165161669788583455445548783147548796098112257251888779076800574593877458888132687445024559153436 (-104644854464262123322403/27125000000000000000000:ℚ) true))

private theorem packedTree53OK : packedTree53.checkList model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false true).bisect 0 true false)=true := by
  decide +kernel

private def packedTree54 : ClippedChartTree 708 51 4 :=
  .split 0 false
  (.leaf (decodeClippedLeaf 16 2878371945219766168138489738017173431843764082581525432962487086805802048073268434257426339750709395332976838767242790801633805237189073166756351599788860717245391554885459903298620152254654390314463574970608013559873333772550227046322106557350188 (-7492717905975031291749/1937500000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2215388435086300299414677057951425148689576196664876911965703507063937703209738817212178126333182001731341798561449818073689918070083656788598870331472185575179161797578074811310423215073932005950433759023787720172787655281182471288667738890649731 (-418648055824721258308077/108500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1398692788321902119313751354730428757482586738085762220574602853785073791846216506514070003474578505989116722706315580119844750271805537938305493856175053251450022887796991115255717935659482300583181080372733959007266029076307476041935899494650157 (-415158592956378646120763/108500000000000000000000:ℚ) true)))

private theorem packedTree54OK : packedTree54.checkList model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false true).bisect 0 true true).bisect 1 true false)=true := by
  decide +kernel

private def packedTree55 : ClippedChartTree 708 51 4 :=
  .split 0 false
  (.leaf (decodeClippedLeaf 16 2890081525549461742236023606247694606959712390781477663507477362525868890177943144317817321998919782639601198384834321247995881695688309271048670267428414961094970443374913217062068261189866374405201751711608497441362491113293590581110876356264064 (-521786272571258979399/135625000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2255937099697407405849900268605375366530829227305817880375040031766721188658864015581887293606801269072660638226724028739094508331899302988452544746928804735146928141905881164191815283980034066855995212616911949986869906825939353125981662832623747 (-104244737210744948427171/27125000000000000000000:ℚ) true))

private theorem packedTree55OK : packedTree55.checkList model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false true).bisect 0 true true).bisect 1 true true)=true := by
  decide +kernel

private def packedTree56 : ClippedChartTree 708 51 4 :=
  .split 1 true packedTree54 packedTree55

private theorem packedTree56OK : packedTree56.checkList model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false true).bisect 0 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree54OK,packedTree55OK⟩

private def packedTree57 : ClippedChartTree 708 51 4 :=
  .split 0 true packedTree53 packedTree56

private theorem packedTree57OK : packedTree57.checkList model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree53OK,packedTree56OK⟩

private def packedTree58 : ClippedChartTree 708 51 4 :=
  .split 2 false packedTree52 packedTree57

private theorem packedTree58OK : packedTree58.checkList model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 1 true false).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree52OK,packedTree57OK⟩

private def packedTree59 : ClippedChartTree 708 51 4 :=
  .leaf (decodeClippedLeaf 16 3303164238258427472767861138675599019998049169581153409954099891038586958787878599129415685571793972189234597770646027877482729637058689502480635714088036528868647924579611788304827701424681921676797475825059702271700598646517828369795833538101536 (-104829356512695641987467/27125000000000000000000:ℚ) true)

private theorem packedTree59OK : packedTree59.checkList model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 1 true false).bisect 0 true true).bisect 2 false false).bisect 0 false false)=true := by
  decide +kernel

private def packedTree60 : ClippedChartTree 708 51 4 :=
  .split 1 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3037362258072157010527100987826239719010206270172031994848135810061459902615696645445230903473235479115822860267251987997249828560976917941917060084617944450126585776283325838568426394450465997600694123140895917686949788920039675078234368862548097 (-104328754319577507370209/27125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1247496290370429684724325611467161379943932113706687744168846620042488837947487605125323837189391064264387410662877162120472621084690756611279149981943828927721289942107596270358380299660686341052924469860712671837468079173388764006238762900263201 (-418158212816664224412003/108500000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2987895619048768638397676872829643461262711810766232654978472212112912303247078450050864181885786752629718239975789699034608089398563186963647557814175454869285025185815263613817185532425627713527309299701781756144692095172090290978552271176212609 (-26023040624854872723111/6781250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1548994209523485418296328240887878959559019571760189595681191811458890615346401023240034116286770116759608733730650852281872906556486075264745758754326231547789664779895569465651760561837022208203439664527703779568529885742032691363185213990060321 (-208759344725411835196887/54250000000000000000000:ℚ) true)))

private theorem packedTree60OK : packedTree60.checkList model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 1 true false).bisect 0 true true).bisect 2 false false).bisect 0 false true)=true := by
  decide +kernel

private def packedTree61 : ClippedChartTree 708 51 4 :=
  .split 0 false packedTree59 packedTree60

private theorem packedTree61OK : packedTree61.checkList model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 1 true false).bisect 0 true true).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree59OK,packedTree60OK⟩

private def packedTree62 : ClippedChartTree 708 51 4 :=
  .split 0 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2793306574377497840063887134624213593502360925944942963034167531702070626054115122177348564963690686834160393525745809298034055408440803770359490426190779999018725528424022286407343880088374353660468819056824924005864901942011331518439892314198319 (-208320172060850661929483/54250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1820216686364265883798466272432442102427022677124895335853136484746298596366103579011117435742326313136939697911615772303855810117350487953008213944814483711728640931799155440901707609335716793537495967330324678722244428013132187474733304029405487 (-208339900534673511400353/54250000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1985100924895900726721533423328662485993639029488702197819639636128610757549077740695608560893121099878754628027597743251793131096455671801997809095678731497549772439429413657761609577936862082070308834775238360775131237228799375641999119397011760 (-59699413900251799646081/15500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1043575698110451273763433263195312827903683602368714980361659878465055390653806387909668832360318047714681599129630852366330012611577999036246937386308212782997471182849209916033851172185462279489985080558744386574675241654381097312511181052645680 (-415395075113602714505787/108500000000000000000000:ℚ) true)))

private theorem packedTree62OK : packedTree62.checkList model ((((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 1 true false).bisect 0 true true).bisect 2 false true).bisect 0 true false).bisect 1 true false).bisect 2 true false)=true := by
  decide +kernel

private def packedTree63 : ClippedChartTree 708 51 4 :=
  .split 0 false
  (.leaf (decodeClippedLeaf 16 2353523985814300145710256984181072675284342631097874507334153249702878891231765536673301994848060506524288218346308931523583719829214009371099140378096521678966076154205026388203586201080658424394506430614555312615888881989443416972055000813748527 (-3745521127978718706111/968750000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2134115289077281824702382307116321116063937717566835478198722411446804520313101092096527075126033762283804570042444271252087680302678946495537139585445132900166143141283911224197879926928472108707051834640053326293099322381169811577102960397885744 (-41830958683013799830599/10850000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 869062299752178826895434348580767808515844590702019652057993735328222265073749317491283384514558466351688982833368592463680409962899819933535869050006353042059351551875141782897634189407270897957712775774446072867759629723345797964982867833413936 (-41622737147909286812379/10850000000000000000000:ℚ) true)))

private theorem packedTree63OK : packedTree63.checkList model ((((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 1 true false).bisect 0 true true).bisect 2 false true).bisect 0 true false).bisect 1 true false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree64 : ClippedChartTree 708 51 4 :=
  .split 2 true packedTree62 packedTree63

private theorem packedTree64OK : packedTree64.checkList model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 1 true false).bisect 0 true true).bisect 2 false true).bisect 0 true false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree62OK,packedTree63OK⟩

private def packedTree65 : ClippedChartTree 708 51 4 :=
  .split 2 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2554057903962591968417445579998015934119728567467436473415445328916495022240873164187692958163921500502268028640403853080841873182378424026476798332870397312305292785822738012344208443321581874725977994115559384767035371373220026059459554246476079 (-26112670587247539182227/6781250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2332741503924484763637807308664216095529190525179932673360998200356085565516689445450770530215602414859866770314158355666248705449818046275206828581229328400935569955133987704681900321484063156658895846582205225044167014026877644309691819251548465 (-104905158659360171866157/27125000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2306014461120825745952762437366926626959536880225311051534736520776969770918703724650604954715326087117844763125261094466897026284827660286573080047631011535742980292736219915317975566413490631704215216053352118570143942118917693029714503288570150 (-20811557837881266707019/5425000000000000000000:ℚ) true))

private theorem packedTree65OK : packedTree65.checkList model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 1 true false).bisect 0 true true).bisect 2 false true).bisect 0 true false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree66 : ClippedChartTree 708 51 4 :=
  .split 1 true packedTree64 packedTree65

private theorem packedTree66OK : packedTree66.checkList model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 1 true false).bisect 0 true true).bisect 2 false true).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree64OK,packedTree65OK⟩

private def packedTree67 : ClippedChartTree 708 51 4 :=
  .leaf (decodeClippedLeaf 16 849219304630252070617545269489856194108101376461727658821578582131302959518042649340118646738789635751665334786768099891080085571613013575955517551378971420286688341569081900853995923304294118024515986438544748154046648517947127194681081363960103 (-26216846252356009630731/6781250000000000000000:ℚ) true)

private theorem packedTree67OK : packedTree67.checkList model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 1 true false).bisect 0 true true).bisect 2 false true).bisect 0 true true)=true := by
  decide +kernel

private def packedTree68 : ClippedChartTree 708 51 4 :=
  .split 0 true packedTree66 packedTree67

private theorem packedTree68OK : packedTree68.checkList model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 1 true false).bisect 0 true true).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree66OK,packedTree67OK⟩

private def packedTree69 : ClippedChartTree 708 51 4 :=
  .split 2 false packedTree61 packedTree68

private theorem packedTree69OK : packedTree69.checkList model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 1 true false).bisect 0 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree61OK,packedTree68OK⟩

private def packedTree70 : ClippedChartTree 708 51 4 :=
  .split 0 true packedTree58 packedTree69

private theorem packedTree70OK : packedTree70.checkList model (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree58OK,packedTree69OK⟩

private def packedTree71 : ClippedChartTree 708 51 4 :=
  .split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3249601589041123455762073535495793805975643963102979115427878094549247745101611359375086361424022432385391696891774268356803598642718234732388200310514017551293835016047762621977019441663555217389654141309089746027196101439464380830393662677049475 (-14781358779516784597049/3875000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3108872831872017641761637802644760325421241563146561418858742634835775329807507217520512972723699286214054742003575435601117077560996524489969640055257521956490744445690320233228672681201137470761742541026524569504668863243766779989762009509216552 (-51964285832652961381921/13562500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1443791435093919948634531289186757242473160097849315520113656852496718326109462904346538890116651494271318395323669202213008518762166833917558037049316272243633632126473787639113584549552832022783408415585231695685790362894022015223860951435788585 (-52272548329464950483557/13562500000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 2275575053375523434471485355611029195951843096505493759958135006914679413575921347911604732392934109521889472875019272485766151174541713399134985917289863758525432748683729044373946813441222096944346886289963965223913813983240286663408987198230658 (-52086169314228047862321/13562500000000000000000:ℚ) true))

private theorem packedTree71OK : packedTree71.checkList model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 1 true true).bisect 0 true false)=true := by
  decide +kernel

private def packedTree72 : ClippedChartTree 708 51 4 :=
  .split 2 false
  (.split 1 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2825810149340678070032972719986618185972935657129320816708172103496618691089082230664932293423510233203755841470831196695661489082460508896424926166812284171531258002069428167086456111843631957519158635122351675980617308287572033310379953195663654 (-104784593591134834991501/27125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2286377184662925867334517615609772671151471281291355184143904066183964759293380202009497348768031774581977613659546780252671949477176054713468134096015516001963852375575239804089006198942170850153036829393046955472121680535218303839783953784717607 (-82930049124264791220407/21700000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2459815313600033161314381212479901063997119617893566117378558614458458264078552653788186331776717124085121579073470808149740169827322470738416480298291901321958733038954806976331468120090881928982820286254855889925596257572446116417642498797945115 (-103749086624864586654883/27125000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2024813639291348952042164470802673054511336643083158461428713330469255308568910271197705412333028384921536992237111476352722746650474469372717805666892083289847145060649476459963014451972214245672509395727111811188741533956680119950241428750549275 (-12998401489985495390143/3390625000000000000000:ℚ) true))

private theorem packedTree72OK : packedTree72.checkList model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 1 true true).bisect 0 true true)=true := by
  decide +kernel

private def packedTree73 : ClippedChartTree 708 51 4 :=
  .split 0 true packedTree71 packedTree72

private theorem packedTree73OK : packedTree73.checkList model (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 1 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree71OK,packedTree72OK⟩

private def packedTree74 : ClippedChartTree 708 51 4 :=
  .split 1 true packedTree70 packedTree73

private theorem packedTree74OK : packedTree74.checkList model ((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree70OK,packedTree73OK⟩

private def packedTree75 : ClippedChartTree 708 51 4 :=
  .split 0 true
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 2478414984499541867298008238224120639924924321041984349627376934940814770470838864399831968869212939511985731937253798852135895733434455883169289643594739812298857058696333810209666928909632782631982278376104330011532410087038550054190224530931991 (-26216503198226886784809/6781250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2167403137144266953222305237959819689828058159298993998896717384449512734273129590467153284886238212450926051102856846300377132185349734261425622016997564925863670099118300408215727903099167112026450185894282274110043945574041181710631854271148162 (-51757498227868340530883/13562500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1906100868541346544423583862836071518578766148843098839777870000328561017986157530857116997531848086295019240679984194028419129447548040805247338309900044451945523868688577114155689802576017395580515985881920909754864213701305470125162488274436379 (-52348231932645764803939/13562500000000000000000:ℚ) true))

private theorem packedTree75OK : packedTree75.checkList model ((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 2 true true)=true := by
  decide +kernel

private def packedTree76 : ClippedChartTree 708 51 4 :=
  .split 2 true packedTree74 packedTree75

private theorem packedTree76OK : packedTree76.checkList model (((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree74OK,packedTree75OK⟩

private def packedTree77 : ClippedChartTree 708 51 4 :=
  .split 1 false packedTree51 packedTree76

private theorem packedTree77OK : packedTree77.checkList model ((tailRatioRanges (1:ℚ)).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree51OK,packedTree76OK⟩

private def packedTree78 : ClippedChartTree 708 51 4 :=
  .split 0 false packedTree38 packedTree77

private theorem packedTree78OK : packedTree78.checkList model (tailRatioRanges (1:ℚ))=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree38OK,packedTree77OK⟩

private theorem tree_checked : tree.check model (tailRatioRanges (1:ℚ))=true := by
  rw [show tree=packedTree78 from rfl]
  apply ClippedChartTree.check_of_checkList
  exact packedTree78OK

private theorem numeric310Positive0TailsG1S2Grouped4Support16Direct (p : ℝ) (hL : (63/20 : ℝ)≤p) (hU : p≤(127/40 : ℝ)) (X : Matrix3)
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




private theorem physical310Positive0TailsG1S2Grouped4Support16Direct (p K : ℝ) (hL : (63/20 : ℝ)≤p) (hU : p≤(127/40 : ℝ)) (X : Matrix3)
    (ordered : OrderedChart p (model.core.parameters.k:ℝ) (model.core.parameters.A:ℝ)
      (model.core.parameters.d:ℝ) X model.core.orders model.core.signs)
    (failure : tripleDeficit p K X<0) (cut : SmallRowCutAt p K)
    (hEscape : (1/4 : ℝ)*pair X 1 1≤pair X 1 0) : False := by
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
  apply numeric310Positive0TailsG1S2Grouped4Support16Direct p hL hU X chart mainPos ?_ (RatioRanges.start_contains chart)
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

theorem solution (p K : ℝ) (hL : (63/20 : ℝ)≤p) (hU : p≤(127/40 : ℝ)) (X : Matrix3)
    (ordered : OrderedChart p ((74512619/65100000:ℚ):ℝ) ((256391473/108500000:ℚ):ℝ)
      ((877/1250:ℚ):ℝ) X ![![0,1,2],![1,0,2],![2,0,1]] (fun _ _ => true))
    (failure : tripleDeficit p K X<0) (cut : SmallRowCutAt p K)
    (hEscape : (1/4 : ℝ)*pair X 1 1≤pair X 1 0) : False :=
  HlawkaSchatten.MiddlePrimal.physical310Positive0TailsG1S2Grouped4Support16Direct p K hL hU X ordered failure cut hEscape

#print axioms solution
