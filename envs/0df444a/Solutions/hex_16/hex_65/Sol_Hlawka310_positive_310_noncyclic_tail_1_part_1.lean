-- Prove2me | solution 1 for Hlawka310.positive_310_noncyclic_tail_1_part_1
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-12-01T16:36:01.444283+00:00
-- url     : https://prove2.me/submissions/05acf3ff-697b-4a72-ba44-7d876fd8cdf2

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

private def gridExponents310SharedP63D20N128 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10114669882353, 10114669882356), (10229753962435, 10229753962438), (10345250532946, 10345250532949),
  (10461157906628, 10461157906631), (10577474415876, 10577474415879), (10694198412365, 10694198412368), (10811328266684, 10811328266687),
  (10928862367981, 10928862367984), (11046799123615, 11046799123618), (11165136958817, 11165136958820), (11283874316366, 11283874316369),
  (11403009656264, 11403009656267), (11522541455427, 11522541455430), (11642468207377, 11642468207380), (11762788421946, 11762788421949),
  (11883500624990, 11883500624993), (12004603358100, 12004603358103), (12126095178334, 12126095178337), (12247974657941, 12247974657944),
  (12370240384102, 12370240384105), (12492890958675, 12492890958678), (12615924997943, 12615924997946), (12739341132370, 12739341132373),
  (12863138006361, 12863138006364), (12987314278035, 12987314278038), (13111868618990, 13111868618993), (13236799714086, 13236799714089),
  (13362106261225, 13362106261228), (13487786971140, 13487786971143), (13613840567188, 13613840567191), (13740265785145, 13740265785148),
  (13867061373011, 13867061373014), (13994226090812, 13994226090815), (14121758710415, 14121758710418), (14249658015338, 14249658015341),
  (14377922800571, 14377922800574), (14506551872399, 14506551872402), (14635544048226, 14635544048229), (14764898156407, 14764898156410),
  (14894613036080, 14894613036083), (15024687537005, 15024687537008), (15155120519401, 15155120519404), (15285910853794, 15285910853797),
  (15417057420863, 15417057420866), (15548559111286, 15548559111289), (15680414825598, 15680414825601), (15812623474048, 15812623474051),
  (15945183976452, 15945183976455), (16078095262061, 16078095262064), (16211356269424, 16211356269427), (16344965946253, 16344965946256),
  (16478923249297, 16478923249300), (16613227144211, 16613227144214), (16747876605434, 16747876605437), (16882870616065, 16882870616068),
  (17018208167742, 17018208167745), (17153888260526, 17153888260529), (17289909902786, 17289909902789), (17426272111081, 17426272111084),
  (17562973910056, 17562973910059), (17700014332326, 17700014332329), (17837392418375, 17837392418378), (17975107216445, 17975107216448),
  (18113157782437, 18113157782440), (18251543179809, 18251543179812), (18390262479476, 18390262479479), (18529314759713, 18529314759716),
  (18668699106056, 18668699106059), (18808414611216, 18808414611219), (18948460374977, 18948460374980), (19088835504111, 19088835504114),
  (19229539112288, 19229539112291), (19370570319988, 19370570319991), (19511928254415, 19511928254418), (19653612049413, 19653612049416),
  (19795620845381, 19795620845384), (19937953789196, 19937953789199), (20080610034126, 20080610034129), (20223588739760, 20223588739763),
  (20366889071920, 20366889071923), (20510510202595, 20510510202598), (20654451309860, 20654451309863), (20798711577804, 20798711577807),
  (20943290196458, 20943290196461), (21088186361725, 21088186361728), (21233399275306, 21233399275309), (21378928144637, 21378928144640),
  (21524772182815, 21524772182818), (21670930608539, 21670930608542), (21817402646036, 21817402646039), (21964187525004, 21964187525007),
  (22111284480544, 22111284480547), (22258692753099, 22258692753102), (22406411588394, 22406411588397), (22554440237374, 22554440237377),
  (22702777956146, 22702777956149), (22851424005916, 22851424005919), (23000377652941, 23000377652944), (23149638168461, 23149638168464),
  (23299204828651, 23299204828654), (23449076914565, 23449076914568), (23599253712079, 23599253712082), (23749734511838, 23749734511841),
  (23900518609210, 23900518609213), (24051605304224, 24051605304227), (24202993901529, 24202993901532), (24354683710336, 24354683710339),
  (24506674044376, 24506674044379), (24658964221845, 24658964221848), (24811553565359, 24811553565362), (24964441401909, 24964441401912),
  (25117627062811, 25117627062814), (25271109883662, 25271109883665), (25424889204293, 25424889204296), (25578964368728, 25578964368731),
  (25733334725138, 25733334725141), (25887999625799, 25887999625802), (26042958427047, 26042958427050), (26198210489239, 26198210489242),
  (26353755176711, 26353755176714), (26509591857735, 26509591857738), (26665719904484, 26665719904487), (26822138692986, 26822138692989),
  (26978847603089, 26978847603092), (27135846018424, 27135846018427), (27293133326361, 27293133326364), (27450708917979, 27450708917982),
  (27608572188023, 27608572188026)
]

private def supportGrid310SharedP63D20N128 : PowerGrid 128 := ⟨fun i => gridExponents310SharedP63D20N128[i.val]!⟩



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

private def supportWords : Array ℕ := #[983079098519564619646291703116710358344255387141943736207909620062160464058950874075150225400859601498407944688096697534080693036540789474033541931382011157016907883032039124523009809460412616618407953274812324977834731858405132761175299374160703237602638178687283892820397401045088863984526217541338832750732259922869274107006999091058123091815661589786571900076118502283653614198774811420675768073612854474457780,
  851663418329877536408667960162069330652096342090071624876769643513021396227917761618310474609942915321179244082590847551150155902013365266092034383704713834668302888477718961944953016877650069656589658852147869213562430002959787171752861523495165143031761558999892257070474463600507374120931091038812412311914021160577419958770911394912955260317914666421732795131042448450360531396464655261422288185885144592708942,
  859795321951592478590742359380802669088468850871871049978575479637185688682696494189775553840784915886675190518291881572938393567645780424059197414447711052843947872570856537527047758314859342690861453532337992998800906728683827827429312030165311261617774460343778803395018560825218810806834747783275074848349045778002970098506886605158581665841472249155728351630765167900817758729050916294006797728464490805190814,
  844234397500784884233894832280143350398712797582694431656736615492824930409482425704478082016072366437053593706165467049892671797980552004045676450978365822124627072574125307264103439841759506900640193915118724500511315376794180111293596948191100630305318393693107279750010205087910165437751266372526329991719494841202809643018961384328139591918936254670144011911805273894753057629692201836076734745627593183654814,
  979950102546174590113094686653572234048343459969671936157413082949073627254293644847382554858017851585429667694134459381885663320340024127125831244979446148658371949167454732964850867535012034265707484079507392144969979634310648060887840102582585138618413147271046731980078096748795943395573438693000928626792042239563709668058215794007278206774925158986719118722703720929052706329265892202169513491150551642844153,
  977786934377665485547962176750908269467983018031519806116948276010520466897767097962078324372489522687342774071760643395685452319246810745179406024496607668012282497197966540246938958729698706241156232768886285073164123694917068302604892129739024143302784517854024459211071027347855971014145267454855946629401228394894823023940308075623052380950390667398748654216806056304573587950635883143383691661823323314173491,
  829435956643240067052742825027228518462666717574366537431649941000912349704147745592591732573282076930867514018222701494858759619582100986803383651969389107272642927731608106764542991418995741855755616229657100889491170707640335686270749118729157998790064278743585533718977723655799222487338339527209839404787930350226119465023444551248996979088116910180340848473953477490039903679199998053735416244073846877248176,
  470629097282585065647540869407119683709561036176240808951401692075075028283147877375816275866933464418229757077966714089058338989385402680210262782292112579045176891041756239603264595067785001765625935448687104767288529794744720254952056718185226818483956875732167079985784739553733285481100652860259262926604777943826367868400221841073512943144261342182286921496239340772899733567781064874736722336068866569011808,
  929313500921310643545458964975313900012824274038574677679011839428890876799563947611995813185631522265688697086480324517589401001846354438237577588125445971795636311647111507823471221289020775498158344396236218488996609103992912434226361232063555785580597231215254974602499407313875917812197915555806126906129687764102964884716011415549603483760644887259986862401143046200710337908854655944398272982844767832754214,
  835638658624873221593604468744834481043934337172938896533270347181325205742441903798516721641887210966446823941243446333050461608268551493475264068506464117953157395538690222366985824149854075673887050329567163853631028228260852209349937209072131851056407138475288993891991667546397112929056784913238942092328350989204374371130431780642464029609390464500800403965333801565694312469781802888477715813968434545177735,
  873110235775862487687404368455546394649537300460041342303356806247523083070651466611484379963124702361398607491318664961405665290769949679370620754905621015791520509138037170821069706677328696757745367262265148959879368477695951844894234682010946497589063394954070711162140611931636536058161754834503748053829644090155252635577127848835654291767736901468128874766199418370426503373802345299757132255785290486275273,
  514658572028430890374955138997984509477297430181825012235489292178875371446980526120674778968519678575990502346982197668619882032758309888283589685425373244756549306514432841269892965150445377035976040982003986412622844040228724032045484054354324149821927660472131298964628945109660555752768886772514037254998309912243971154146266792841806035665215886017903971596242722119347414503713241895170752033844698794312836,
  908977037344635143879817688408823080995968851368892068536887292499453933139849675917714311921338383683800107603661778199874775541885225292621252335715344595814778386744250665829965383429946196842449560946610728530217004166524056909161828913261363198978143429584445736947404211069539218089632982709231148217611495850864806051345613739884266733585263824925533797814066672230641944703938968050904767134946071658350700,
  523295270913734040229991989246137683732017636851580871717871393984961559145743367357088462486514708011624610545438157379774387172889621680659215392229786810438763067892795151203628990275822264199502080965296300184860886190221510788857535878826397198513157533946261963753397881318304109822176828119167358260245356086057600167663198139439965320624937217957365649643102437714778689213724442997303138506115685619598723,
  1030340745100171390781793927332951251836381911461186074830013767923571050557411143354182940482546886143849807848284760889477900531465117536440310223932734319922059087957475762194109823150442496440563720301713209745192824491673585824539873415882577607832501038283565180570034418392767353279903708223179971526150498310308078238764586389625401427117788426707485568091249615438771340562598663147084820833290550053364697,
  559049501697161690440012807900006095132300459063141472910688657081360421127357792883442260591349907224735731744516113774454323319052042564832200663165218619171834153590290519646421048829704968797535531313658851853912526559983688117420234179399293842577614609348469138243251553697377769457087908287727862631843854903465876186694082348757425303442949225738495535213578694008897085955779065925401121817475005411678318,
  974995935519199317414370298315945187021263487634976221161454601557369580945245117389909920909853842041847952936934356169807752442676914890988882191116166373148421788908415303416848528324815042406171469587116089533896451764550052460339454838864086205924822271576817119733310077202653863556869505343643750213964074135868972466974029097572917484371519825555033565001742622230638424425393275406383125003008413300297070,
  980478384600333237519631615126217433397488528836794959388674092160441697025941284508536896403257759033058972924035153045460944357284941431207833376647130064831399996747103484530615270524204681041140600873578273519517418813707427743690184901135487602636274615465615743615217645859421665371604550629935432227587652339765362191607569273441585786942757944015216655498729666692696062887612081927618030349858016430079784,
  928227389108666203755737674869469081413170784774948107595292589589330527961366122670708634374004806466899968071457832649504872839975006157728834827715592193377951235710083618807626217734885836677920563849034096018064434012285099139667247019594212656257094692653130965491976655734600441148912021656685491909638233979475275793919945477647275269812738088316861320522926793795207509941221755309955156612135583242122885,
  983111576563028534068092089062534930641893409061160822616902530886138324121293359455984121232333857834216840312393216294494130112622769636922105843245900325429366417561524732499064261990048556002175140382755616944071886651352160479024304471192735743656451314049240086095629655667322772032343533174240336924807079307951748252169945202798954589753424905686283331817659900980240025787443120633620224275144825964320457,
  874062659698170299116855605390600118186847136421024084362673003791778509105737846765929640064586459252299167245716685559899385930479120536408013539194036161780870013230183402329395305442815090546643295412765554695989253395836431369865910229733549115710132544282021781967176522358133539750487436710108365011000047386099418231871224095696283031772265525064184562942188828178584234457197462413308900063041805566254509,
  1072437994969086263419069197111335114678891532779191239331408505493275802535779317998970754861556466392829318177670170920881334026934347638771521425110021318135610520067448508457806330573604755995312191560576574482887799724072153150673023347238778081332429069130585888585423489455695640096612059880832420108887548800911776176456973778929243376338514551817299548419886170031945346552739806959310610682532539862052460,
  612193832906427841006469276445666589046258517045132882664865153088668658067491946718455068813341098463544143717288184675846502958670390642735092288799826385045288541449142163389919533432775078276330648741579212640477351542559301952363894232232174490301923735623527024745729273648043783819027701637300814068689698327405558985169769632158735824065921787231108273314077778671489356687786077020727089748688770616694081,
  935091950810546527271696717536082498722914502635546448559522171565343492534301417242582116437811322880354858251182845105682928643914456548972685041136042351876875186853361160858962461323092346387060543197118740817899572483761383668407265360281034232416196445590666168606689689923422857850313886044033521133030694389220514293740400468679873027441699660056959341532589135415289288563944076013429610725891002529601160,
  845595823935318371271161423184853522620058531549442085138038539068066525727107589956040182579097952321113105272824842934031276257069958710433710082520667392645427813899575301224608573065685689785235478833686147811021425350958305334649457874384615025116765086476557239407780915426447722078356684871569198767964200146076080410730229990193176275879798229755546984442724638669815954228816391609025464209464473285682026,
  752989689395837032074692817816519399115101581971955246757200448063696541275941279112564955751084911836707767921605427557471323914698273697007403215790323293296816194568345266615234653546847344322545126326879332079673366105478070288839841340613095635921325050327946785276988818500734465962798569908673106861477963165903257282242844361958632808412761345524947700268437592936744046384477444358257343837686678503799928,
  931840613602496820354720772169408223887066641416573122285757706257962169402738606744580824787912190414173672814264822622092067752366026136520200198238584791839357789364763762978217343335677414587995150423772562659593878248183713952705660662767151820219006911403435596475159907519204839060566458666199349449370245956435737689503074957037130844934019962819662852036412419115972627950754130012461633339839323623027590,
  1125159037796568634539742080936587928397008356024425894709690017554498346211615548492418260571152789962989201131319240318481482098780082108743397264546192328486438751199661412008200569735698308599319312385916714727355200293832263645375944109292434791140517889284205489551404240082993012579082298346621322885372953054747330779770523058898603376518179510386658254805354528880336054152386724868496483414235445744514358,
  615585420682308954965556201330530184890926607663147281007874049703173923133106509225301582186611332033420648219644387093695975486730281355818807937405555383365129925088360112554000989708632697409289639456752630197920493799265115149657314246760930220903170238069311020218420389998663183947502304945824045769418587319460847923669702449148014525660869377473566867908701414617766290373944695879465204211990108532908192,
  1083029540206787965686336534136709808293618190654560713105195921123116243647354242265130671659825239374164433628835913824515676991664348810189516204979207957856242486986813384379618992075535286039492475492608103688837781973455587992292274349074458453539238733380172028869803553238988750521013841158580839648477739582467739864025465479829407539126129342829388190694865298284457693197417339158121373032355596608473420,
  736978684515499094445041103348700272275428477600085243519721329252711808759787927125719804396717543863003738850934412713327214682020738520978016235911741303139334908804804494253750110078726044251878760486915877962870624655115883198318947024736664995388470738343723552164600885110984256832621860319411473542203097273640004142853734406027640289490645045242919387300566516770766973967497686276110565552371493120299701,
  1063873194933098869554043137326218858747371117103664751265592287111601210400331754470142132718585038377399839517084716664943006940584298095648290364282742423109646476131713900997674374850477576134461987764717672731720623062172687632033076689110009706873340472228749472348151712617780239394155101093790705081324651113410207962354106076007909700598278445100655963795688167998107684201766195497074783437484369066558284,
  1133339072629132962743254446543445724421448284190814509763821258004403648594312971291823677136245529022405506664133988601805000681623576831065856126475260641592529236976301980793840435349849608631182494700935293798231251399014822546941485792713467930688073242844006448920617070138501570246456588845247717902742866177826273325654390005132045681042074156537588755791853397215101172368876478541955322015746440764316435,
  613247081984993409268778642220189199868830908112200058386009924639104421304594065114458793987568970677030662512204782521942241958040477586994299023132667617330211337693500078279893108182719763919870943073856518846463048310430330743551508839551161756604419326710209751032912386157678877310649843809873899744939088359399289865461113554708425920446784634219458767137092118110650163960026402492802843953655067577824872,
  617672339240486232330770858019100805289347978736479412097282435274623686361119246254573965716053195326104035292344362795910907320422505876235003722253477061194920102006722700326985943787043751952923744431150073747140908469697212057084809802410127703134980079633502087981474210572305917043331809675839147765755774649361195005303807530899818962681260790937744819174482661898503755493234271044678534068222591143252592,
  613549889523873744655107749908233734238619356235530196187701889291408447251856325461223018370249776497276874936859451008597749773829579054508776129653613028530475487781550009869189367662488948817029532243860050736962228001659994288146907746820051381108914382397412661509779430893755142660562232470305094458443260667420830390409062088719684100620491244581687284141521279043419470925608137146778247829924060895017684,
  613533491876331707480201102831636996979306056190392426477710219385206299614648820416752818838668500601252777662546453295281952686120377757130057893598466286880757344139623182281799273252307711576288681366641343434564146992964980200399227546349338934212688952478873816338503084914962998128685774734300779865237176618621612498271514857418799075132699764528626944442715113352148075460033856878185097210685997517407689,
  1131927985576684370937372715300612709902490261494052593840956140866261512624362554070009735824136644242649649828048244697307596840801996136881167281085159076878799093611950563321348029135482192580342763665585913258356989565935652392579519973625568103654452726594385147157820961406856749858186354333321578644129563962921513290876389644485367720083904241995335269167773279612713117563722011681702017136283109272361903,
  787889838474656999787621806243378993639192865361283107566162392372540317272938026557202759072583985780929079262786649701571987767541628438100565437688010635365627668704407805308705179546182694161646674042135498650026710768876892158317249277539129217599418674702297679717602788159781824445960413694142620356609648245890825221798615074052572174469501486680927987727507869046724042048302363035730506448525672269880706,
  617265216963642908550423409336824892382951199044986331168692661667227736749024549418089729435391575061498678557011162146944029946610825708755317203746075809660733201641864363763468632334226240865492991624948685796612461662793879193865801612489437008021146801865361010345947243717406040099444229500936989571752848453492678643624742174072172531456166490907742212996258146776235853795021049523278318810047863243345755,
  1179371848435434413669099479482155494327626165342837474355320593745821616788883877286969704657132144366923560640183325628618553734856503361654236332416278395046490747543108854258945525598734581953701448598649737401282103842835721201403309515308826031917906055737767255968840085290188717398622937453283928263923767210258558469164903075954412943705208439085047834926527741477551362683586061421517144919119147987575025,
  812090835327306919864161154176111181912815590478969621365549491735148723840520990037815908382178062499444557915259100525922735299774184439901968801934658635126828963944100934597933195714857246262897709811531385926126078828434236254227636394350785570011687908229702653954352706244085985976227273540205462423435565746115361867669744864348267761718458783544646876727231283592299292044555172853631353907972976169544876,
  1140752008972731818371287217525234602801094193780741687133351450224937252666977349631217444082726550506468973211032754360699065128098712777205585335115417022733838732677615807335059324880851780190388079788900111446848773567045068129146635300695274387229261807841116226783995887606061107291678833326520477392027347141182294255565718053863517374715448652900188064720964230415138450651314862276320023555196133286647381,
  707665287914549130683639665989423490854462144412137495565058613656619793611116732367075813103439602802994271548451171071531634731102785099603085973678793508712719166008004484794682436747035284727272641851589496010514106332978813895146589389084470626779012434846762183583758337363678059980806920065538940690909846660220882858612473040995458410836668089586532525263170217665353104978737276169028120168901525333927520,
  719632973564484893946693785840288350592327983407601080222571149740330795912911858206644753706565428686071006970074715860060126259736421438929133335781402387366020667777504189729130035897757478024411204981945041180499187171422810359263751482120871687484175572732388320166776312553752302445466541220219570142011569604245198436048064050741142402502097367586104451645057714466774500719401247291089435344097845778446560,
  1079335039030390580689912954928020342533595170430313458372266324349739996521240325733030736665568293007142722547701960315532976918040376266527954658225193738669775725163139363647387104783618158926126529583759536518973918817717218433773704678109481408967326883890342623334147248366864969396445969075813402242588451291709630130167106031511051041034146754498613527512946328554291027510367709795459616974803937446958411,
  22866638519122153767058429759022441762274414741329516379005027797886877725630223553621213069924669109840]

private def model : ClippedChartReplay 128 740 51 4 where
  core := ⟨⟨(3522239/3100000:ℚ),(36981639/15500000:ℚ),(877/1250:ℚ),(2483305489017/10000000000000:ℚ),(432366728627/2500000000000:ℚ)⟩,![![0,1,2],![1,0,2],![2,0,1]],(fun _ _ => true),
    (fun j => decodeChartSupport supportGrid310SharedP63D20N128 (by decide) (63/43:ℚ) supportWords[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(150529471/39062500000:ℚ),(300751241/78125000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(5232295683/312500000000:ℚ),(10372710013/625000000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(9967775520681/10000000000000:ℚ),(4630177799/156250000000:ℚ),(300751241/78125000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(18501904831/625000000000:ℚ),(-13687423367/625000000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(9967775520681/10000000000000:ℚ),(4630177799/156250000000:ℚ),(10372710013/625000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(150529471/39062500000:ℚ),(300751241/78125000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(9967850746141/10000000000000:ℚ),(18501904831/625000000000:ℚ),(2387203563/625000000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9935908720341/10000000000000:ℚ),(18501904831/625000000000:ℚ),(18358216463/625000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(5232295683/312500000000:ℚ),(2387203563/625000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9935908720341/10000000000000:ℚ),(18501904831/625000000000:ℚ),(18358216463/625000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(2432589437599/2500000000000:ℚ),(311500615069/2500000000000:ℚ),(10372710013/625000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(3/8:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(1966326641879/2000000000000:ℚ),(21022515607/250000000000:ℚ),(10372710013/625000000000:ℚ)⟩⟩,⟨⟨(3/8:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(4763903416199/5000000000000:ℚ),(103194018517/625000000000:ℚ),(20294249651/1250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(353358980533/5000000000000:ℚ),(38898437669/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(154454106343/1250000000000:ℚ),(-22555900717/250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(4741950608111/5000000000000:ℚ),(154454106343/1250000000000:ℚ),(290539776609/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(5232295683/312500000000:ℚ),(10372710013/625000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(4741950608111/5000000000000:ℚ),(557957149243/2500000000000:ℚ),(10372710013/625000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(2432589437599/2500000000000:ℚ),(311500615069/2500000000000:ℚ),(164719107139/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(353358980533/5000000000000:ℚ),(164719107139/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(2670699298703/2500000000000:ℚ),(0:ℚ),(0:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(353358980533/5000000000000:ℚ),(164719107139/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8223412472051/10000000000000:ℚ),(2129946508483/5000000000000:ℚ),(164719107139/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(7152821986099/10000000000000:ℚ),(202512974009/500000000000:ℚ),(1504845468623/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(4375502123203/5000000000000:ℚ),(100147170883/312500000000:ℚ),(164719107139/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(7168228923341/10000000000000:ℚ),(1328769141419/2500000000000:ℚ),(283095044707/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(7152821986099/10000000000000:ℚ),(202512974009/500000000000:ℚ),(1504845468623/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(8223412472051/10000000000000:ℚ),(2129946508483/5000000000000:ℚ),(38898437669/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(3992242527991/5000000000000:ℚ),(529308146403/1250000000000:ℚ),(290539776609/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(2065198398137/2500000000000:ℚ),(202512974009/500000000000:ℚ),(198436931087/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8433046008837/10000000000000:ℚ),(202512974009/500000000000:ℚ),(44924289177/1000000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(7402123318629/10000000000000:ℚ),(1270295542597/2500000000000:ℚ),(44924289177/1000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(784980995119/1000000000000:ℚ),(754834197493/2500000000000:ℚ),(330829712159/1250000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(6121899295891/10000000000000:ℚ),(1270295542597/2500000000000:ℚ),(1504845468623/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(8248840317793/10000000000000:ℚ),(529308146403/1250000000000:ℚ),(13092257399/1250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(4255351899781/5000000000000:ℚ),(99438365127/312500000000:ℚ),(290539776609/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(4336697346827/5000000000000:ℚ),(754834197493/2500000000000:ℚ),(124933526543/1250000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(361493545117/500000000000:ℚ),(1270295542597/2500000000000:ℚ),(198436931087/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(758237011043/1000000000000:ℚ),(202512974009/500000000000:ℚ),(268824336073/1250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(3/4:ℚ),(1:ℚ)⟩,⟨(5758846055917/10000000000000:ℚ),(45851391617/100000000000:ℚ),(967196796477/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8890033755119/10000000000000:ℚ),(754834197493/2500000000000:ℚ),(283095044707/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(4375502123203/5000000000000:ℚ),(100147170883/312500000000:ℚ),(38898437669/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(7196402830633/10000000000000:ℚ),(330431416149/625000000000:ℚ),(13092257399/1250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(175360311691/200000000000:ℚ),(99438365127/312500000000:ℚ),(33227991621/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(7168228923341/10000000000000:ℚ),(1328769141419/2500000000000:ℚ),(33227991621/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(1394544058469/2000000000000:ℚ),(330431416149/625000000000:ℚ),(124933526543/1250000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(5758846055917/10000000000000:ℚ),(181477770323/312500000000:ℚ),(330829712159/1250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(784980995119/1000000000000:ℚ),(754834197493/2500000000000:ℚ),(330829712159/1250000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(3151712957939/5000000000000:ℚ),(1270295542597/2500000000000:ℚ),(330829712159/1250000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(704749042891/1000000000000:ℚ),(45851391617/100000000000:ℚ),(268824336073/1250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(8223412472051/10000000000000:ℚ),(2129946508483/5000000000000:ℚ),(432366728627/2500000000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(941290787/625000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(941290787/625000000000:ℚ),(941290787/625000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(32847516221/2500000000000:ℚ)⟩],![⟨(941290787/625000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(941290787/625000000000:ℚ),(941290787/625000000000:ℚ)⟩,⟨(941290787/625000000000:ℚ),(941290787/625000000000:ℚ)⟩,⟨(941290787/625000000000:ℚ),(941290787/625000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(941290787/625000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(941290787/625000000000:ℚ),(941290787/625000000000:ℚ)⟩,⟨(941290787/625000000000:ℚ),(941290787/625000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(941290787/625000000000:ℚ)⟩],![⟨(941290787/625000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(941290787/625000000000:ℚ),(941290787/625000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(32847516221/2500000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(941290787/625000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(941290787/625000000000:ℚ),(941290787/625000000000:ℚ)⟩,⟨(941290787/625000000000:ℚ),(941290787/625000000000:ℚ)⟩,⟨(941290787/625000000000:ℚ),(941290787/625000000000:ℚ)⟩],![⟨(941290787/625000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(941290787/625000000000:ℚ),(941290787/625000000000:ℚ)⟩,⟨(941290787/625000000000:ℚ),(941290787/625000000000:ℚ)⟩,⟨(941290787/625000000000:ℚ),(941290787/625000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(941290787/625000000000:ℚ)⟩],![⟨(941290787/625000000000:ℚ),(941290787/625000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(941290787/625000000000:ℚ)⟩,⟨(941290787/625000000000:ℚ),(941290787/625000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(32847516221/2500000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(941290787/625000000000:ℚ),(941290787/625000000000:ℚ)⟩,⟨(941290787/625000000000:ℚ),(941290787/625000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(941290787/625000000000:ℚ)⟩],![⟨(941290787/625000000000:ℚ),(941290787/625000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(941290787/625000000000:ℚ)⟩,⟨(941290787/625000000000:ℚ),(941290787/625000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(32847516221/2500000000000:ℚ)⟩],![⟨(32847516221/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(32847516221/2500000000000:ℚ)⟩],![⟨(32847516221/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(116623942919/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(116623942919/2500000000000:ℚ),(32847516221/2500000000000:ℚ)⟩],![⟨(116623942919/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(116623942919/2500000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(32847516221/2500000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(32847516221/2500000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(32847516221/2500000000000:ℚ)⟩],![⟨(32847516221/2500000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(32847516221/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩],![⟨(32847516221/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩],![⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(573127527003/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩],![⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(573127527003/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩],![⟨(2034868985073/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩],![⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(573127527003/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(32847516221/2500000000000:ℚ)⟩],![⟨(573127527003/5000000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩],![⟨(573127527003/5000000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩],![⟨(573127527003/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩],![⟨(2034868985073/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩],![⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(2034868985073/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(2034868985073/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(2034868985073/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(573127527003/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(32847516221/2500000000000:ℚ)⟩],![⟨(573127527003/5000000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩],![⟨(573127527003/5000000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩],![⟨(2034868985073/5000000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩],![⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(2034868985073/5000000000000:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(2034868985073/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(2034868985073/5000000000000:ℚ)⟩],![⟨(2034868985073/5000000000000:ℚ),(2034868985073/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(2034868985073/5000000000000:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(2034868985073/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(573127527003/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩],![⟨(573127527003/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(32847516221/2500000000000:ℚ)⟩],![⟨(2034868985073/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(32847516221/2500000000000:ℚ)⟩],![⟨(573127527003/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(32847516221/2500000000000:ℚ)⟩],![⟨(2034868985073/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(32847516221/2500000000000:ℚ)⟩],![⟨(2034868985073/5000000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩],![⟨(2034868985073/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(2034868985073/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(2034868985073/5000000000000:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(2034868985073/5000000000000:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(2034868985073/5000000000000:ℚ)⟩],![⟨(2034868985073/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(2034868985073/5000000000000:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(2034868985073/5000000000000:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(2034868985073/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(2034868985073/5000000000000:ℚ)⟩],![⟨(2034868985073/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(2034868985073/5000000000000:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(2034868985073/5000000000000:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(2034868985073/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(2034868985073/5000000000000:ℚ)⟩],![⟨(573127527003/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩]]
  bank := ![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(-1:ℚ),(1/4:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(1/4:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)]

private def tree : ClippedChartTree 740 51 4 :=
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
  (.leaf (decodeClippedLeaf 16 3314234939455273368221161670073907785085135619827022363834127631666197071749231245039285085990671109597590066069425570230982853015280161166589834847906878314328583104631618929960767608801742918456754034726351647094878402520814354266649257477025921 (-59167018820026393401027/15500000000000000000000:ℚ) true))
  (.split 2 true
  (.split 0 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1962781335444650156060331879145775357839497763142403015671124600185416753917104019831035471463574345223209055308816313567309169489768654342994612419441598727405746284667791235079447186009083982632909416381294814977885647131295934113111610305515648 (-52899546310410006977103/15500000000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3314160210809148163426178984814835442121954480277532929290817396687308373491717737472023775606766262517928043596906587194683098031813151068203327734620173709542522821759417749821395552775348604783412836331245413636080251754467695999367851608133890 (-59165685927719389394169/15500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3313434517254013837102123421968359895749239517413590420401050037819923985633141426156563048742806218780438907375137887335403764455061503640551634336956967098460736444454000816639563515264363865250056504068362711013666683339261890494250906865389830 (-59152729545905646113949/15500000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3314075662469894138003399295642262736753598266158166482269778337158245852752168324025040882546504820770574367580023899289681826120383006212523113313225635811729100961050688252381016336003940682779082949259909785655775599761029284058412106044166407 (-11832835341407217623877/3100000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3312701400323436186005630282757934421136641803033440172733266996716141875853415339068186632040825576864081547476429719354279429654667000443649375144979256372718349986519429930954486725630420356895284374844747250880266579300099970997832155912491268 (-59139640879984751154267/15500000000000000000000:ℚ) true))))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3314222436928211314527302754075251476805198022723789332182489217580486107260965097907865758762582215539933585252163956821969170609875012436052584959451409012691608840620075566173749170892833506470485942328299027615206869199773190765962714519306369 (-5916679723263537410733/1550000000000000000000:ℚ) true))
  (.split 2 true
  (.split 0 true
  (.split 1 false
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3314057455664860396592020463697737097917353996360501385603729467536242024948630070018664566059453237051004426113199282640862374743540346651869959818789180189014529527486190364085932441636654020917177174435850297250221020569892316467326233759731970 (-14790962568013017439191/3875000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3313522451694347450041304187271330027426574065868664331367497440516734080064138684534099748886215632539776524038042875455024936339352074609604865077123731307946770369777914062056660559043409327434482142439501501347741157307338739595150064582414594 (-7394287311182254188351/1937500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3299210678732220434369456228265584326815279409758027950606681093686146549599029917890498893567593193517523616935220136886029098458973710898617217681426125805126089186548174548043675975836443285341256813378102599449968190619866228966032151258923138 (-58898799274157013636087/15500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3314024271874284341817343815535224617273955972859285843772553723172777022129973544348118676074676812871057246627644397187727766628089935874503378228586542968230008931522298013670414090846304551151876963899446526798343215713849569728044931398258951 (-29581628576434205991321/7750000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3312721795070705871412970097415718344420915521414466196703467640990598397812732419691637456361594691109252383568995300922863089534063129715693063619174329458597714137601854788965253813891035728876899415814880447128625205909580221031085013752893700 (-1478500127206037646297/387500000000000000000:ℚ) true)))))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3303667126362551063052860408705490910115587329012944768843226457492467511327361053916309167136790869509080609585051298323796808140572643298368909456872322360518082619830690475308158582313918717827886908429207888781837633345217101802338462825206017 (-29489178940537024478079/7750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3303667126362551063052860408705490910115587329012944768843226457492467511327361053916309167136790869509080609585051298323796808140572643298368909456872322360392777129616556515560289543557716540174752735819079601056864570281992148197523444103401729 (-58978357896868185993681/15500000000000000000000:ℚ) true))))
  (.split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3313159279330137513027579941162287579752406092413858431984023734707415573828680707390811409502917681063761868335002331583942687634897113892123475037478298670029820848841181342023187179680785768558727995530800025340721769442366229014176004292759818 (-29573908381081933862343/7750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3313163915683922959528217769990531373665821885348282369986213995202998312538096955939214557403350946601220527156036754669508278516583926893054010167469255855516855922308343775838365869763380342723929800684669387592405732916141336808943028840063104 (-7393487305369214961387/1937500000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3294709795036957322638334708325778668383087915943227515013928515995980819054920853713757336770015994810037067289279370951652920793724270187042641629237191423905429660294279337753020389975328355270764876345372711682161284364064236736363907567931520 (-14704612427587330572777/3875000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3295498991010793106816142110547490552866267862004763621528217523249997562576495612388173284842096696131599350485381656209614890167774487589939069572317433410308173096290969718983929937611252236286957826279758237326052553506862714810048379076759818 (-14708134439394365028609/3875000000000000000000:ℚ) true)))))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3302528432663479918169557058920364998499021204885249480454068206114356553321603910327076200407739337542098327117291113292315508611496438826524859303627271389222643841250194479384618098155744593671660445945158553027398760040017679546880626155606273 (-2947901472444632404347/775000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3296032796822462759910409302959531039024236768304517185649498802611973524750346978759098703990646018765577608072535311064441387048821593109061694207477257712479853985302194227842778109692503314631657427152384572923213656897196019442799925256540426 (-58842068258547982218309/15500000000000000000000:ℚ) true))))
  (.split 2 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3313325354564606660754022800442235623366042256399895536768776878631225058596794424083512826380025852335012582786377160743544004273502299261513959891491164520273028249870347626823323367414951931415916592222963763208893678253843945483325174126100610 (-29575390328895276258441/7750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3306673358994524638155771255938461121067554969428579591264816462964290537179046441635776289703022043610140374063109571995311011208211225647826050644692316335211507033453326884616069142583551266520182308348048282104150639132237821166681750946984066 (-59032026921902565245169/15500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3298592428769021161343780808503749192571871948928403070582694817184695565265811105065197665255461970105705313103368691283913609170199831130588383263682506359433990809685956636384154299419704212157758382842198293026290801376354224520232729250177154 (-588877621545030512163/155000000000000000000:ℚ) true))))
  (.split 0 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3312771336334187201016528097788516756360127363878303355654148437989584256238834908310565111598796695239297921397760775251521329110400525298804490847062206417283711073987066374742249801312388625137542298716999678680069309637791651536224947914977549 (-59140890101040259010769/15500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3300636617990532703488619208554947668681012838313560830151709672732366645467538105095202751946850957656100377407971886086850817455083599586970049939362803659837635347825865403729263152977612819311989451226389423753829014273093414423681610593435917 (-29462127728895410780493/7750000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3303719220225307828658269638415444969743963741676696392646050946131858898108908381145327382771621173758124482764699773079178161457046568342140496470072376645855269605920024281954899992270202408793733679699742613549037622762521281736086327338225935 (-58979289129123156003147/15500000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3301585742123031370198578448273633570486161444988898666406384687976781043032893218783635001849485459905627245647985573248660988534331077178218386912591224634209584796890465855509593336307652844355620591431562086013578803290522258623971357306572930 (-5894120099728612995033/1550000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3301418182213473999174497588683878528607324667933667478327048387885103271733346972230028331565478982950510994598210223821791131235344631624291075153813276251092577770864060314108734005458442841051875263683438420265512735465389584074603314253680917 (-14734552463948205114327/3875000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3314091707379623176005903669242689292215209615764372286623799042341014032415810596488304771921265263704112160239009477095717823142944379785120457148233717478317590909496790341422866035843030270338269315700791240326648475422955390369238742100103445 (-29582231337092661637347/7750000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3297473218174621465636179773962989865914896136750686588034268676771600252430426078083340559901749391195678916675566238044103876933607763091655791280045079575860699628654799161808299617981331658424534192598247447490131710512579767505325661992014101 (-14716945679114791082451/3875000000000000000000:ℚ) true)))
  (.split 2 false
  (.split 1 true
  (.split 0 true
  (.split 2 true
  (.split 1 false
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3312893913193254010953697940834084954048915785138648743139292419307149435478657542357659068032035971142175225346924352129570786215552262737042262674552317268889337899810373791012785656859728371259252886736767838396207824961912055687457638315479309 (-59143079050068657845439/15500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3309297405002382572825400225924277547312864854941139787435307912291943118518627456604849612118414428420606453517870756258529859810562052569041633949360962592274125117044604303235142401094529765402656342088192140585808559887541283933874583583846529 (-59078873368162781599287/15500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3290962839770443586641542431916562916079383545765677033342315302979707535513712517427441669555846876623509585668763787895334066645658680007704664711889393314647995950652597986413905492097241804985951959930801551157141039949547602386554090141798675 (-58751556461336100830043/15500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3311464171082960426549924203078877591246111956190292587981271644008276832800302551974631166684981384500050856329977656596629447089835692933654408409702142906624389503532077850120194632796156921612506835886670397743366574889055225191266101930512659 (-5911755493582884971259/1550000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3272425290802272948082874035248819473430699795865382404314580671411934398018930806277717714026503507730964080664447078288617769986190535958707590103825508121070360462643914909619608311537975594637544290470543738754210939477350437958186439895974018 (-29383157032109948737347/7750000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2883166820629497120344600958663589369820562291113916422218511922086995556344051283435646743303438565492974729850689642231955271676807939197666939431266265676308408365344767537361295083413796407540780287845438847244172789146574001386382643937431829 (-1907008837540091383599/500000000000000000000:ℚ) true)))
  (.split 1 true
  (.split 2 true
  (.split 0 true
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 3313992624852659688512894907612195669733557383357871620493441547050040597984995702126405262665050496588742454610514149436983693244960652890019148394293926318265094019709138064350898245169193591337716962823740135671023247114275581873007679882416403 (-59162693263386991311747/15500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3302927680027648214869827022166585874586224114516559271213081899844003069307005227292830832645459548710236450627374116414515908301861358667142938057746860382687378445876119393837925999068774565369937100042922324589447170801785039144766166094336275 (-1842661169988240459777/484375000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3268554169813878226579694681461716079176979792672113930222018883528134874408874914210513062281357327055529319646228035695229457286310486111447021294287489566129508375734883018804524366048315622216898795677689978398923720351272593623431725716234370 (-58867817394343498418841/15500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3022981617023464452821651731887267891659625356663879236758745245410225874390727879521729005688969734863728983350156515436397119492303577686362586603209005513431463839912508688119782557214976362378065914448801247834020374141274495565757184775282818 (-29447086412744980524273/7750000000000000000000:ℚ) true)))
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 3191238542464636152902776031847639737335776147463706641420287801162886837644007280793150821430577622413668636104542411468000593068106133732835532755016040220155315474980991815293433550922232737495370647246229498520257795009598838835286369290965269 (-58752480206416574665803/15500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2644354071658140687855936768178316616363296931636202411812546980101016899176887197807672063893028174371218744568280637574568461953229279244148103230986509303276729121918389802077993190608040386640463825396939836488713386201346100498296653675516181 (-29581437588039515172753/7750000000000000000000:ℚ) true))))))
  (.split 1 false
  (.split 2 false
  (.split 0 true
  (.split 1 true
  (.split 2 true
  (.split 0 false
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 3313248542163971493908099559856904307756815598314113472586053586786540875925470119841053141869010554732007422660204331927451035908981913853374372560663883609303978457674383805628352095271149146991617223060081808409708509930837023833260218721779840 (-1478735212387000931169/387500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3302355428945264065419622216662335034457280144678183634394400541321163608180010648962582367886065845833078348179632274343892786626939981722028206609275013288009408454158738210036241252528838274577838793109029472939547925803574400717106972551041152 (-58954940579915405008527/15500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3310985089874116930057490932609222113328226322280432266802484294913829057924584546380732265218133184088620208909457298519272501627005537870247306831878188518170131989742094059575172119271427901292271827760396621481496387684559763305454298891141249 (-29554501394290708187349/7750000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3300588952106109750067226516392922255604688533643168152982629704331903919479417633193648965176374335641845145770720040940189215502410237225857944935577708619423418936040739693663227722578797595444204124104988737837816900899299987584132736235360534 (-7365425622812874533931/1937500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3276505985400538472217515624004089921991669618831936144927288062156129578029059500058183430009857299837961877941047885574490222541916443536005366560512975934031445819748997783798076540270537661582761836945086249860038091280787901674969678792380694 (-58493467183936914194361/15500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3290774989301342955474442400857470798776691612283751980663117769855673201946348821372316525162005615193702994021490203906274027207956169078438468104578428619917207446026589465270624363981221989549341707892219894937956271360025148564077879881126170 (-58748203706058192590013/15500000000000000000000:ℚ) true)))
  (.split 0 true
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 3287264462030950928622617228064008680926708087008670349377522836945458070494043802267875398771279118179862746406580753300069820460014688579226677441714568697412831668752723646651869667623344176291116409518630681187919596122803841370971348813689110 (-58685531271172901334363/15500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3041273178771697285410598715644410262412603000556255421758168231505688678593094807550617094159310526472083640703549349851161770894048285251589031364617234799321831837372926051972753762438276242075001068649913127657524124402124798548553311262888222 (-475742035679795527917/125000000000000000000:ℚ) true)))
  (.split 2 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3246279224803009488057138087601588374357036340369575965077330584100166490559855885665279012196554668608280853089781273190145436352975792197793139548245160336594550948941585977472601787135998281466614000536521373960306073108360157738480452386705696 (-14696161850476113844527/3875000000000000000000:ℚ) true))
  (.split 1 true
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 2733843826358212878215496755955096664059965024075977157351322463175046127105850785887988796712860932192795813118326970642399466947703144177911077979824780859564219532680945262805242797032165384318132522171393568173659063162113515148136689753866529 (-11827697491194798314301/3100000000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2378581915208298290739829715021511367806813633792739185776259364589988606348502374024520839140214380891484431145286239305627155675414989428690370810025296172477930810157912198580601535909269569617033597928077422009585739156310943336021179250040961 (-11760404921833531756257/3100000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2097061341249218842632044493093351190384174912826318657609152500110516609432962630103855020081833876093954325299590290758513113068416419472297603076534162780510483975864175872872830995696561554761992754440594852229915829300088416212780027157778721 (-29548198176526645216611/7750000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 2348672953220517506058908997846020281137985903084917506456687581521812633800141415419357133099824519523562420090868630589880659568841490995135837771499091068130356503490332847577351544848085515232975778682265266389566778383685961220687019092697377 (-58132356816268785475707/15500000000000000000000:ℚ) true))))
  (.split 1 true
  (.split 2 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3023680404098485285931327494677264758184863042085625260315445379246018479981196874737590202859213340539266679849441501547896961304378097750534651856387378952878987035299894046561527500953192487865035750116148886308657758338512981892942148506529920 (-58342865051419066473807/15500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2567292245608250411171487500503585365670291904728289374726314789957178262601757160262442494160776480030588840602927183998953279213658369423912043668884548667212387399541607314997146131425853523003802680522054645230986825447297513677829930274865281 (-5912690658952786090431/1550000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2071859372324698559361184456902072075708606024004024609506751035431023195767121554760951151537289232634061575064647339166950651635433738044105277678516222998258670760881439906878544944766738451193396524865805718681617714374877777183383915632021786 (-11635579994548531774053/3100000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1914146453080969250389908061086158040263035574981598739316541507582615156759330312367538291999617766586199539897190969506630827009259198563659696686433742811580776031960005442723982639137657683328083863621775677362111322620689344092136685406015770 (-28535969538077883950583/7750000000000000000000:ℚ) true))))))
  (.split 2 true
  (.split 1 true
  (.split 0 true
  (.split 2 false
  (.split 1 false
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3306908562784871856260461890399197240546478555344193057235616131174625161743692439711205133428810602947779147734177747866121221551650856120796176261147900278157504647859865377225810496039636677149804342744948752324496740228956732961330058754543899 (-29518113189687562620381/7750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3304685665567173224789773162183386251443186376892554220990271764704267999404281177041279257888842345252202919616347177838326155018374351482108667642880238603841947805861258187223555345947257151977097454965621009718814811875734537555453245333049628 (-3687283895136713288217/968750000000000000000:ℚ) true)))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3284740071582546745220280019147405435658129314919781833101553745966416430658588635467557143193153826210303829340854412688528026242945832281546082552534168354831491395152475416729869195331006181811228421289877633982607734321805307217955450171969832 (-58784006946696429790179/15500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2969574467986490280429665606667139950453816012824940049878840516056308071083002825830610161037853825330800532947957634820644211172685668814768568310239593201162290728836045067074903671703245380514531021853779047655375323106496330581375363084833049 (-59125295748345226425093/15500000000000000000000:ℚ) true))))
  (.split 0 true
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3067876238181995196740030222645573478756158547140392748435531436451138032531444281046748614506849893801992701378894848171563943669479457214447678994195378467370914488294611034167176510154809081679942565827714448928796185259380607269873683593187625 (-476982824757173470059/125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2340508516533015174119504966616029516168733517702562067480030962635772644270674292464087837292096196078845195058701287843148627023439684675213940317552580225135057197642655037456902565448862728845254854289662470490245871893758292989699403028975747 (-2957809095905760668751/775000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2938119229917428505814171422584165480305475451775689614666261895107844953420216565991608480316519499527062572288207515070120537894050796968434216293908872838705915758755015384211353162931610277150096939409426511756144113773466145709188116979929378 (-11827857446022418710183/3100000000000000000000:ℚ) true)))
  (.split 1 true
  (.split 0 false
  (.split 2 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3111322389486571685138931631121713823032374948014661298817061215253662220664000977758980394232746879533509312650221588306530385466726106931628972187999490653216842784539224058775708550368026517367235536600423856228093662200297072196080507900154148 (-14604761843481147736449/3875000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2294107236675830037012927241923281324685454860932007154757243347842006709284159268686094693611031034935491025394631363445766803006587632378624920274469047811793988483107245743053971401155525297597481305852477778290770385083117735086970834650681636 (-58816122973216678831749/15500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2959751987835161542492049158194549893749579808654736346645780059230835933488733977894615021220012541112292009551379481173131129296481153946606506395412386219397391503382812445175966860012453993505447708672650553751931230978074555525244847198327076 (-58866599143374904011993/15500000000000000000000:ℚ) true)))
  (.split 2 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2135813366674636058227332937526019402489410097376131839667600107831336443898429575750619555483630278411540387947360804057810263388538171041380710107718355669763929520978436706640352833487171079915637028637988280982997176860907654293173433630175363 (-29495347336282065832551/7750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1464743612741665734984521745193714392359322558567047407054100821899047253892658189112703129579117896150041035131984595280223024976875147917120201925024109943025940869739087829334796619577569074760029755121064169890883238503166817992474097419706669 (-58698599705976452566503/15500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2093132005369193633804334800793421465316937914247409373139125316641286749499261225837719271599913349732318448239455397844822353266558898650227434736509928967565208229727474491877391686668053132655189478595220442438927370793000849906639804842844291 (-29573839448706156425481/7750000000000000000000:ℚ) true))))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2805095441566309719669929976276660541303464153203140056684071495640661644020830987626690846080843542041590916815281558934955489985869840119533371215966769808818116025355044994744840460423773960589897759019358565790583309113762871751206957165691008 (-2942258963620421715891/775000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2437245491279029496451601044006090870447311371257421929147931045370105124269182173590968938541194089538198531602899215735855712200665393530751259322148583162265388198522467266746209498318864299818721084363441736853351359648710996193938854023360641 (-5910038159306790998751/1550000000000000000000:ℚ) true))))))
  (.split 2 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3263986163176453420250134749719133582176266596581573297225135681064141649940420395897651452997844086906022897473788046760160174978814898004816321362942049465183833091752591582632048075700024554026455731427037888994690352571804134081074662918869280 (-59051285728535557644657/15500000000000000000000:ℚ) true))
  (.split 1 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3295977941984979729877211319889810028460769943894172149613060279240636648998817401518517218441874040821233941918127775954512149168857272457121247896707641442557940389580307746723760538137754530452728169148429771380242536091408243818753728754483329 (-5884108922163419172159/1550000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1355367703154372728799676636926468263969197202753543333806331885796015636974820918733640068560491768214761756223791183878231719390099345656457169560442686479466357175632687576833462456049151780066627983838672288961049324614827035750645224874074414 (-29526575156678530870701/7750000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2998294986636266878901789270041236832944241183284329744556464027056991323949623237919640294412040700961075737626341332408526225653356080457420523386828594567694912243242568325081776201839735916593031046618827238142723543472713687729015773251821697 (-58802064826045269972957/15500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1447814618067701773423980856895491430148639138226829816868904727230316659935478334510624305496742463580821018664208248939198014640783931363330381090019376515047734148424810911320425480640428708290169438127168229827856680217052864323754274700443937 (-29549684120703551484531/7750000000000000000000:ℚ) true)))))
  (.split 0 true
  (.split 1 true
  (.split 2 true
  (.split 0 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2548873132037057356669293807275153589371524197074969668201765131732366281601177612404166639197229698029191837380725154976097892942546677541318619893586033929216226127408882945337473351428602478670322679048953206471470820464455441899536436507119919 (-3679465660830991168809/968750000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1627395212503266862115205087833271479536900476224438795827104452660010752548632559854945719745485378212941770489205406170360402103175305169596991477924047850709375105839268472530417592381880867447345281912960137105586256200347023287776987212476719 (-58907639480406810759603/15500000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1818489748766943895504980838008341644905445275444451918635940594739367117297608973060635484794890596704836850227696575495287019108607346475335604965822088250584848048637019141479688544369192198972773056878528523184913803291691154462345317177721136 (-14750442082898764949871/3875000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 870401502729001183874686272588380894746215014008826780165328384372589210333653309725043321856124236991059483542299326581390855710755268097988100973800975754858221732890689677136167136187325212446482433505501095264649678121525893322595293395087664 (-14704030708127354034669/3875000000000000000000:ℚ) true))))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2454897679002716121467352567075662888655152888848291735331010047164319922573797911441627949059186150386678535288775243963030265726190036353607963149547587026492902140527511702961548912077618932008646815443697835558340608592040115333448930286915887 (-11832891274174955134977/3100000000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 1699310425382091893947737343987654839706656403729523829352699497529039158385932302416826646752892023957593797000007291470072567569411940661988179567644394543694945135207020837711754402062166333642014745252284010212048835351669578846926623666692400 (-14785956198914686121343/3875000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1138654264735600494381724820169832861607572995998332128414365379167988595351544985673080641941113578199983252921759943062524643790059560560460288265179087731836940695014157179138325644588260606760809251247971607286488800415566620640364528524222768 (-588836511205461261711/155000000000000000000:ℚ) true)))))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2352333901519619885927622777319123219959438292969559237161616141635360303999549309277986815632309533574425062130772991774516264253219749592502430447953374439495613083142547272652494582938477118442371312441767414848071767888914155186670651130269999 (-11821227104594334843843/3100000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2350698857496201363245381034506670376204920320780039326003792950397298718705446292091948919740685118491820534720961714008552723500586284996460847950725344178513040394070062457338791608193198419576503611544775762383682013713362951221119668488962353 (-58724876003470646663853/15500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1626560069742479752576373162576548663761811705948521020763812823682137822941952642498642980743348898208571555585985339272142277610652793280901038547614062190966502491072901974326517404813464188950888434550166584525396832245144471583059866800378161 (-3654954684944029744191/968750000000000000000:ℚ) true)))))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1292952457322548250377181578418600401454505120410629729165612811906850473732099068791191646353089276299476718708203192707616088261675651652027408683484141303841709618005260870637549614262884988658912853899081825882277402801388874093572875603534119 (-2364564288450268995417/620000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 605408175574305025791656563881347661396704384577275808831806035604110717421155240826452206194275093889757783133508497111143516936313117539140640401798792287828187128580853889644828572277208851704814229843319176459013958209853455309253651757617447 (-14667759371701756841799/3875000000000000000000:ℚ) true))))))
  (.split 0 true
  (.split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3232022671335404526652262300880170021331369207233227276444752449777710381790495911821323482194179267434979923589316987026215176540674012952244810350198747019125679437145944122667798636903961205253096312243493131174502802474236909063916231598821662 (-58404344091117861805797/15500000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3063194276219790421851632724636710156432000369269533375335058175458862958788633203681742150455804273564641131478778552820374995631240090029613447693301693841552792591263691576850667170588228450767466917572130507438486146615766419542016582008459560 (-58706122976726110649877/15500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1411136345130910817639524258475180433416474316401307709396946703137844693678790072774005576797168383951955140130778191149071100487959394392377374917223863825349947914003775077397759587179441110498857694344750702378939015638133740821499744386306335 (-476571676377514270719/125000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 2057213651655368272486446857545860290141244945418919531309555772943072209446997052553272257143293845791645929770547895091145227775831960646672695408605496462312724522585702321936098958984262959025437033458716708688754690796766888193847287783674134 (-59020845758979906413409/15500000000000000000000:ℚ) true)))
  (.split 2 false
  (.split 1 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2850604770305371189586490967068232490162493600163873471260136668752469020462171184428768571339655277683871408912739976028165077167879632079778017661025740376000309225764975302130300306539026944925287063681648103444388962476379525513352655984415014 (-59156944440463569080901/15500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2380723077155331127488232411009538280023574174514725979730041934232171160246135631398027498333588123619331305209095543338966363653347206155711660254332110797109385634312307560315076956604163469317486552577230965049663371389546216258731109209624871 (-29313446868172854217461/7750000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2395097727409805936875350654739423187870487332614226541278602125462930621638625495511149157709940508575980652222191542277179300604882111353208482245316100085480055029157666682511031272566953978717938794668499387600348084972715548145623077348725018 (-14663036291715997198563/3875000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1903933216865101591024637275259150795860907045919948531623545266530041168090328736408653323549670646083976916929025354609461049828256750638888788096439856772275889518795396564460396325683299752510815522223945142793675302779704357095350526043246874 (-59027981088559229462607/15500000000000000000000:ℚ) true)))))
  (.split 0 true
  (.split 1 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2592152661121605435999142152907941575593258773261364228652155227239390639726727502929582503494058024429886081284064251661565074195666061253694489279783143296607066529164269922345970394370122208180874199926146709711469160294120423335375878488695062 (-5912788024879332520329/1550000000000000000000:ℚ) true))
  (.split 1 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2524316892588339456829318004198502918362851149928878420092127826582832888069119926453427097029048709343258053331457238044451058316407627482461301587457837807159878442999486628269419031774745801033572978391570717426381226358672207437740058900275483 (-58879511416351319828751/15500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2365988406215343654061969805602654813471446212183133502383171241924300507196146955855191546276142555267642835455032147171297996899467110577774488461389315711752801528472062681627545491229554930865285470749599324504718854331426668189513023463338268 (-59010593165537998686183/15500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2378982725388349512514824350516612999729048639289160579345531568467820851502028989363903855508300461908214457382066969395949965709021095222756612716142134462763802563787931841210189933568313115120650802735077506860981532711929147433479482089427222 (-14706045688645923585933/3875000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 2188007666398905197073014485003965389897447902929304787790176341172438665771017589895336879923809299813934273490990292285796444369065856128053750173082462215768580312746974043209735364662288765609833678975220747386979463270322875991410625174503554 (-29336932631739630353127/7750000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1789841901055713212208388526029090541238203498668454311304987304667941422970399198648234156114759883897029593624193406372995152257947984463200242339087787902312778554055055703897313104803228739532675386910121817447103041576071565352696229036314906 (-29574060758065827792297/7750000000000000000000:ℚ) true)))))

private theorem cap_checked : ∀ j,ClippedCapPowers.Valid (model.capPower j) (model.caps j) (25/8:ℚ) := by
  decide +kernel

private def supportIndex {n : ℕ} (start : ℕ) (bound : start+n≤740) (j : Fin n) :
    Fin 740 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le bound⟩


private def directSupportCaps : Array ℕ := #[838705327921520752708757, 847422600953403390811483, 453204584350181720476086, 453838961482731155333325, 800820649282341996362230, 309086820665627663477540, 478552338222115545138563, 847122969825658145309628, 836324254552698534199318, 293748569293733089300347, 487364981777923425860292, 435232158987428750635205, 876192624060968245606395, 873952281399218813910608, 850211482011186602787558, 852549588781717535475871, 279691952838264826796763, 440444535966097918856884, 255613853268529504939478, 406041142239545286712470, 868892000883566880216725, 295515691965977042802447, 426195813142096591097646, 443471314994482217240134, 438619334896214637703631, 867681631534032522096619, 864458889517205861964353, 266066510407169563996655, 889397862732536549612151, 834160436702693495020312, 487364981777923425860292, 446985545939342188488508, 255123970192478896102672, 851468564939848415004781, 871988259397754720483340, 868712665369138441454660, 888995671257527595525500, 858129857020426978843661, 261535402801934414351472, 889961425486230214561033, 748064492586635088510556, 863472639677108432565834, 264845313842536120149548, 871495694174159615362880, 424553710817296239589579, 872819281497204711404457, 439727400798455677392850, 469606423951780537124264, 293063715881249406462111, 451268216643647601714804, 840097732709407656867021, 798836651516974540662262, 457601340637875886619568, 848194682441334669992538, 832957921906238952809876, 313959985752270802035995, 358830357739719397998125, 283743210917808770601179, 270086945516018875203554, 435347848333743429986007, 865701560856193128739190, 851274205357916805640897, 430680983972958438054840, 426632446079405686279481, 858444188068990503923510, 867680568786445941414330, 265633768471316110462046, 274250739838817360051601, 884601078745083178708741, 271768445501373517536385, 267354557677863242207257, 866096254287329523387827, 863515835782061516773881, 866171464357299018315867, 430774424613015193085292, 849725671995274881539447, 858033750328119181041554, 448216920144456071622091, 875423389099732180276206, 841970203031691138577349, 449443466333658303107568, 248984807481962734788978, 264961165012591289573773, 868790343565093927845415, 801580135313149094179432, 483487743237842391693898, 897966211021987687256595, 444125814487965091890179, 892641463463075839572011, 865272077388528737180024, 267830732213130439756446, 269099198041058268625765, 285179445093215595952169, 267405089035276970379834, 450522816104208844714565, 834680911786754178760390, 820557749611163154748571, 809864866997778512418038, 430142442586096239251870, 804063370065702691946842, 257425238354455568159847, 251164153815201652988874, 394923142534466341538319, 938150661257409630728112, 918141672751675447745552, 927261585735723636846234, 232765796391161773375728, 899608837919837888600877, 911911408748520145589136, 393440053196103336573837, 909203610513969182627874, 386999887705996155824494, 860176491281198786874320, 371183442829768384678164, 871178889370940072103098, 227197420892781507092653, 381811469600506846494539, 857307734553974361029794, 861984826835773951362677, 871097630455143202474700, 225587239973196099741212, 242633760448688713527747, 881760370624192770899573, 914022155524886410988904, 220430401677387946443344, 927474482574931410605913, 869107521912774477701614, 214472536240189743885945, 343502806111812957999417, 381480653832918253208408, 808054635819442885153604, 244783597363444772252390, 748139472381651390456901, 738442153642157949090345, 157859352253767284008757, 855652608266614489155414, 256386005417592252839240, 767883498619493228399492, 393196876927171750590046, 856115537174784186972688, 366598995740089815252747, 783024276956435398275847, 775513359407944990656887, 676751057741230491912710, 609175498430416658880506, 767000924494155366328378, 1100460641243401525506091, 134276721554171304019374, 534164930355188618202626, 150745322273078398919657, 1063002131423498926856968, 775260040132318845641138, 783183637068578196347674, 991107964095435152795802, 932158997479195456251345, 719992117872544135682659, 983209568838258979911274, 170275795364763634636979, 160489833304528587002832, 403462255654470140477176, 1009020256492800709852192, 199752429655448883687868, 751748350193553668910347, 179433882168495803337469, 154071176318103549098106, 592242162100994781056550, 612739359069395859976934, 1073120101565963587969141, 585047535809852461762355, 704974933176576116188064, 155276842831885159720595, 1082883346228848714480429, 663723690485546919884251, 279392229309369239407800, 186470467442626358143110, 507401010815933191531946, 994490531381728539484760, 738804819699800572620155, 1060900412866089396925794, 670200190008048814375291, 680940048708266315052093, 614114596415993178520463, 931439069948685335402247, 633327547375810364459356, 56779067532795160638218, 816954775111694736809561, 124462205358602995982478, 957869493164274506182047, 954519787760621633152996, 965849457277865162880635, 869182443235891430753303, 125507836237604743311110, 761209693073405968944433, 1026905780553304653358871, 801083211984452155404942, 1421787014855258579994384, 517455566967961202821913, 820200362971506717936172, 781493431443526223586849, 155338037867673946373867, 710649487093615800337930, 1491051856409146532613828, 768884469981073973785337, 21191223736659845962592, 775472034985712828675277, 713252572564646107155542, 762337142474735338289123, 613698532213537777667368, 327627237957248076843625, 603221087630973245008863, 185313098832818231195467, 360842600674988238979062, 160476378012864408233489, 346426309228804830176914, 350525870308987842718965, 645833912759468113778057, 795679668612257334427705, 448520859793758963619199, 115388606957755006845656, 636064146205266621296478, 282923395551786826235161, 240330925586958756454079, 1141342790460846718010331, 109907255010436911725532, 1072890649056687510569487, 320855554528146334573066, 1087547419195311412482573, 925284577354954411217085, 263954843407318735783056, 1257801498012138093279175, 1019232313662855750781436, 163496199077576028635700, 1143744737054145497835909, 382271609826671980061412, 924764847986071266585805, 86324227953561310197116, 339939016890838315527354, 979434529460851682738318, 1085480984156915408744824, 1017330410914411721082445, 17020440190163342171324, 1255764826938214647173381, 211070206613846272764738, 1177188632823312131899144, 1184831256363739328843920, 1169016110166124994053568, 61440632216668918088107, 1165506349666652136970037, 946614399633847844074084, 1224205384429756008322967, 224098202507786444200447, 1122942970515633748513173, 1110189662647634097594318, 268957621640858068882994, 68661271803464598057129, 52946591395137487187443, 59684895282103312643227, 33607055851658923245803, 1010159558229589751028355, 346929900521538070423087, 1063616768349638417947377, 1277877588361219023789249, 1200864128324398567009905, 14806831195356352614169, 57646855140127208608416, 18503128942667081029, 822972143073454848854704, 70901253082106778905364, 14288105948913055001010, 1297984649994142856603909, 938427826879219000353283, 825305805574667768282654, 866684482231349520924026, 35271316085057585939282, 139440434986959319306997, 172815278906008760136187, 53677366006147781882510, 169794246011835626661194, 919896943617920745143963, 922557195618849604318856, 39952664126907184899394, 291538415656146289860196, 858395691084778553835493, 42248111893412286904541, 927647404098305288800067, 230181212449349185871129, 863663467452361001401220, 843753425732775635769889, 891978024569017624161050, 27687866801394110071986, 32072283137844616774193, 1129418208964645494379143, 962046756797296510656324, 17101310507000873809148, 880878560730016024990942, 5004262526099823782713, 862908394032228248191278, 868137793712541958716645, 104917753157393328615508, 653689938277394120899721, 248184570005052336143384, 161595320747126119376560, 554042832965345681501749, 673334394891612926189040, 637647431564713972850191, 718964948844521485636378, 82419661693135760660137, 759420803518362887822564, 4274036376794051058, 411629026361111384410872, 586683329528655019169350, 33340549345295951113090, 1163130646301459356946026, 1004123334262856645903892, 478674888847195295360063, 376574158120992930690006, 67221956394796644627557, 423414890608437887612686, 514099718252465776802050, 852659624133977773896777, 320865909668195960831857, 54325699634605494199280, 495466813499331367892241, 104048646416046566243773, 884229819954826745157318, 278526963741192201307280, 1124880922916597172096639, 297446477257463361640604, 103199993541248338615939, 1082508232789583198125809, 89924084729810611192936, 268895673448975848615236, 1025781233679617868811101, 1156798960512025821561950, 189224007163024685283609, 510139865962443677681209, 1149999861014083157151046, 1101141515998082301124104, 1058899873876592688634772, 75949649097458315007781, 328081709282543692765444, 83151049099021245097212, 16755453623240029547327, 235844098363922432905109, 1179974306736892403038822, 271475930225741043009523, 70576711361838876365894, 1146678330256727602614378, 1160314109840204650482874, 1153635649876336185399654, 1148392793376738432506761, 1171664084896585127399050, 1271299431524293928403669, 17738319235193742459409, 1110289227502787039478372, 1041148485360253129505779, 272355086564766548639065, 64253297083661293769526, 58357850919588067093394, 18520846433361117790498, 433128783254091870020266, 375467053282140777319343, 857324861535279273976008, 42480374243761778910321, 11783932428777226642682, 7859819022623323290005, 1536772650557261926974125, 464222475880503718925, 1030925101959450365463538, 1358047100975710601519520, 927773498796661578918264, 1063637359257244372331152, 120978346973555533230511, 1078545155985756373144546, 251950138861815052484401, 625275647285623462560434, 187190286391633943937275, 990007703148758481783149, 652071316356065521045356, 238360081289424706674218, 252908325564021656309888, 880373804098109097332543, 56442957852699478467660, 695020751302575226269315, 82889824430150514435981, 757793327863097532134682, 163492628619306847547, 1042696228158950071011439, 752931428497506828354871, 744424147264371536771802, 1056019262947292598357601, 1117146836818700673678981, 2730166241522242362617, 426913922070581570222928, 422130360730683434242141, 410441988390120145418702, 1095026596496710915429499, 425903010711419992488536, 228092865646606543, 430339738542568650343390, 606623402912861164860850, 1115576972188123134546760, 1030023477130409348132723, 315244341805115034920588, 696004633239875142268045, 184372070634495151172, 336742946326618946, 916004481631140837754155, 1090897930542101621733166, 17021546346292436154384, 429940466075530557195573, 10857559488219862079370, 863187869650072138321424, 873536270676765252884208, 545323071550643116359084, 203345749623764821395429, 83510186936910095629976, 620813326450385830572700, 422597906372669812286418, 487971041442240764265047, 955579786380955596627831, 595310432818200133752810, 10553909553723734109480, 361424576969204032683282, 36744645424524097568020, 765792026855488994908583, 865700079390929694182308, 316056195868013226859599, 331025788204843289291974, 45493519293259505340658, 1254674271389926983659, 684721999427665215392524, 23713407718215100052631, 889961673036971699014188, 871066376875093317615747, 1401595630802764176312310, 67888348571541332107834, 1418554783833513505286605, 1434878026665302626840008, 1171780526597693680168481, 27030449910546253379041, 111635414568770659369266, 8331162286647354583115, 1390541890024226014347295, 113951760030631372958130, 1347099084680348198885729, 9717165361881420193, 1374424801496152136577072, 1389047757918367148360957, 1410428900794860318009353, 127097478802264351755689, 1277947630531342965569910, 939962838840212347877, 1360800208346583801750928, 1374983626108309750544313, 45479227206321798135590, 137069220736176980447359, 2262234813512588317853, 1386733646474928416448155, 1478275178684496434609102, 1468620309980781833516110, 1444393590042090823298067, 66442403452212256341622, 195569990618856811812, 1515503087997451095927910, 1513330982121815756535287, 1560424242155215417073486, 1613145179201858430708133, 69096898060564339521809, 76838112375797959959, 60608189181487489906428, 1705384808969125813759470, 1647412312265020860098185, 1104131096561889288678395, 115410327964535345474420, 10235497007445925293151, 21634130054016806869698, 1117388842143497570136966, 4659108180374225046905, 1211569292361779618933164, 1131357260809053949710230, 1150456252205047004604045, 1354240102936092972953928, 40653206202023598036828, 1193732277780939502754948, 2608169355195410902871, 1352621959724304391883462, 30739397380444695179462, 1319916924400173795348872, 919320272894464781271, 123734871747092870611237, 154517804501384375984, 1141790461855110993132489, 66997300167557232538045, 1286887852168268772309028, 169877350429907880187261, 1326875276805996629124967, 1000990193361892790786094, 87991633991034941590, 817311303674810533718817, 1040098641797107664841595, 156355470212355239478655, 1096734631684607575385966, 130290185184961091579194, 1019671580658494995858538, 1247113336051767455341092, 379156139349422051961, 1050529686519828922428652, 1390737527617304204745, 1063290347420797902457914, 122708140748255359767198, 1139706844424451486922292, 79768536531443354328833, 146203240524775047176208, 1134366962373204716614284, 364061552506281848331, 1150730183928784668163782, 1165872397969253046308344, 79322374236721720272260, 91882844404618610582, 1495506421413859853089065, 1308543771705039812299113, 937459886714607833790, 114850567242311007017, 1514607193983203962558597, 1337079025632882635389448, 97322720782009639585230, 1406793219565551809046763, 1239200407491277451245243, 168592148426121965981955, 1251312568499084692815985, 1278255457257576101258334, 1250930839295919635188869, 1123897264255164145254768, 1338553363231872590323031, 1204625228445430717342096, 194486007952916830740443, 963706397843118371604, 1306425260250306620804094, 1024433213054103722199247, 587548045008824574572, 1174683024172472026755923, 87874601350112875898734, 176748230090142933133, 1401212809144420026047126, 1154129658423606269534810, 26497603288614776232335, 93899028096703150799, 1137688209274850272385004, 1636370854967234374846160, 973664986105273848861987, 1060787012657625393145566, 248149532211220564967154, 1271304133563289714675732, 12062753882079134783466, 321064559523366549666618, 1337145465679355284448140, 362253580848619309172437, 1582168916607351326454874, 849657850337724400190, 1122101287415564827216589, 6732962284469213564466, 385811765982031064910670, 1722419169471288376993374, 286314027746446296057694, 631129938532313600630076, 1663024472618657419334044, 1262241542775252305166083, 1634361817180986126713496, 400516343460183677259954, 30174468869392686031131, 349553141817979370003104, 14882369235599976632944, 328944398695010541068466, 1743770248918710176726676, 111861135936212629941, 988664994019177483229341, 1136493958433268277918488, 915098106229294272381749, 318132460842790909024487, 739643306233204959331125, 1270278105136831349777920, 1297565919683703575584240, 1306784644005637812048384, 209926975514410652884479, 178656882128337093329, 309805917282105872365367, 272870131639116676727862, 1180722261156572263308411, 901636108424021295747047, 255021917573238742795067, 115122090170035955162, 261902661908034786744107, 1191249609934999233117052, 829080596965645793509127, 1323091800079526684703744, 245959457450318151359, 238375695081533779506289, 313487233281657809302615, 356350673764256758091765, 1017313982120185059537830, 1188410085868522908705728, 90189182804582649859, 137441022223963034250, 1237239644288972999810452, 1203064839491389332062438, 250485442942135356772818, 1401192486109965320315938, 98133323278876580046, 245401779297235092272232, 1245607354434056228333959, 1159155585397275894800107, 252101225150881812394265, 253256453271185569242731, 1211291582648396571067489, 931994062671539976798209, 6811595529145993170896, 1176775761433989654526934, 1229560592540065528506212, 1257103418908921327011983, 4246868647110169301643, 2228879097850510422334, 1176469079661714196225744, 282569194089613602648198, 303899682753627821677174, 332627387539746151932633, 1238825383646237289909078, 482596405150870029762, 314382891182666650959854, 1353798066018605656170318, 317783505640808725106702, 435774650402975140885707, 1276995548246554504297792, 486706051526810780274890, 1342380014625091477400143, 454715128007088763922956, 432894575215705934534217, 1449969250097587933239, 389952650439029598322684, 700444902302101231661, 1394688333496511962158377, 465075874860576322776671, 451067968788315628290249, 1533428422878541896843782, 310952627593007316481819, 30247101056764705431137, 1516616846332874258011894, 884437503619106292883421, 8223688001891534606743, 336828851091384710633156, 1160841643715051098281118, 1704247343839257942935219, 376095122387650784037277, 359638032899169598342713, 1610798138475726970965749, 1593330747452263550537459, 1682025286351674510149569, 982708605928554195298357, 1093886880488406809013792, 1064924573708687785516844, 6853403328739867623320, 793677217588933659343658, 746976168442482920622010, 314821957340351405743149, 9115399917107927778182, 330007104422251589462845, 8772783967656962893417, 1744408877734227119255682, 1361695145509795080607736, 369369065156278463181886, 3628629218512399609901, 342140431778865411681614, 753229218179614341431505, 429593167166026861778040, 385949269413184337766907, 28621265094123039063580, 1460217690470792529329537, 1482529280579246791810780, 1496922189146172855326416, 1508262794679725311395456, 1475461944019523197858358, 1351460983479653574456097, 57700144649048132929105, 56828067234515547587872, 650224062159064247943166, 545096086232554881807540, 1663219064325906729242456, 1436332004689028548513834, 1422152673319370719903534, 1325762561137514527685310, 60838088976326728194585, 1716389786861193340263620, 642213814752353307955800, 547566741425515044528128, 1529102462681087169012061, 1558940720570134305985562, 1011889608053134894946612, 1134571660514745613049842, 556220660488213853399141, 1130468704842053930161958, 28704528081088794049557, 22665957050109188225041, 76762727227602194626318, 113834251325434970758248, 1130099031917741802367215, 1085704096378947221292607, 1091926174590916427401053, 29775879177460092540760, 123666149710141876297755, 72665658860801451195514, 88135144202293743630938, 1072726824902145932458003, 74809030531408215695513, 249307697333987458491880, 997683782449071122810931, 122042223239545551446702, 67165917535959173146406, 1070376810634850300566510, 66218666380584663832197, 135854168737808722670743, 188545005809315341107860, 1013560424422075293698285, 864655766321215574813389, 1162840578777042492678387, 1251765360210389295812668, 50405230988590805644955, 391048029275700908590613, 901056704656582289023763, 339395524252338307287031, 308790430664930698155205, 1360592844447296828312121, 1209664990118201990851089, 19666127276316259054101, 7188672443161255235429, 433026932996334443197054, 1197601554384698216479615, 790444828501214946042686, 47349449122933364170774, 5330684296886932783634, 1097135668328137295970366]

private def directSupportCoeff (j : Fin 740) (i : Fin 3) : ℤ :=
  let word := supportWords[j.val/16]! >>> (86*(j.val%16))
  (((word >>> (2+28*i.val)) % (2^28)):ℤ)-100000000

private def directSupportUpper (j : Fin 740) (i : Fin 3) : ℕ :=
  (directSupportCaps[j.val]! >>> (27*i.val)) % (2^27)

private abbrev directSupportValid (j : Fin 740) : Prop :=
  (∀ i : Fin 3, (directSupportCoeff j i).natAbs ≤ 100000000 ∧
    (directSupportCoeff j i).natAbs^63 ≤ (100000000:ℕ)^20 * (directSupportUpper j i)^43) ∧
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

private theorem supportThrough740 : ∀ j : Fin 36,directSupportValid (supportIndex 704 (by decide) j) := by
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
  by_cases h740 : j.val<740
  · let offset : Fin 36 := ⟨j.val-704,by omega⟩
    have atIndex : supportIndex 704 (by decide) offset=j := by
      apply Fin.ext
      change 704+(j.val-704)=j.val
      omega
    have valid := supportThrough740 offset
    rwa [atIndex] at valid
  omega

private def packedTree0 : ClippedChartTree 740 51 4 :=
  .leaf (decodeClippedLeaf 16 3314234939455273368221161670073907785085135619827022363834127631666197071749231245039285085990671109597590066069425570230982853015280161166589834847906878314328583104631618929960767608801742918456754034726351647094878402520814354266649257477025921 (-59167018820026393401027/15500000000000000000000:ℚ) true)

private theorem packedTree0OK : packedTree0.checkList model ((((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 false false)=true := by
  decide +kernel

private def packedTree1 : ClippedChartTree 740 51 4 :=
  .split 0 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1962781335444650156060331879145775357839497763142403015671124600185416753917104019831035471463574345223209055308816313567309169489768654342994612419441598727405746284667791235079447186009083982632909416381294814977885647131295934113111610305515648 (-52899546310410006977103/15500000000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3314160210809148163426178984814835442121954480277532929290817396687308373491717737472023775606766262517928043596906587194683098031813151068203327734620173709542522821759417749821395552775348604783412836331245413636080251754467695999367851608133890 (-59165685927719389394169/15500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3313434517254013837102123421968359895749239517413590420401050037819923985633141426156563048742806218780438907375137887335403764455061503640551634336956967098460736444454000816639563515264363865250056504068362711013666683339261890494250906865389830 (-59152729545905646113949/15500000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3314075662469894138003399295642262736753598266158166482269778337158245852752168324025040882546504820770574367580023899289681826120383006212523113313225635811729100961050688252381016336003940682779082949259909785655775599761029284058412106044166407 (-11832835341407217623877/3100000000000000000000:ℚ) true))

private theorem packedTree1OK : packedTree1.checkList model (((((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 false true).bisect 2 true false)=true := by
  decide +kernel

private def packedTree2 : ClippedChartTree 740 51 4 :=
  .leaf (decodeClippedLeaf 16 3312701400323436186005630282757934421136641803033440172733266996716141875853415339068186632040825576864081547476429719354279429654667000443649375144979256372718349986519429930954486725630420356895284374844747250880266579300099970997832155912491268 (-59139640879984751154267/15500000000000000000000:ℚ) true)

private theorem packedTree2OK : packedTree2.checkList model (((((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 false true).bisect 2 true true)=true := by
  decide +kernel

private def packedTree3 : ClippedChartTree 740 51 4 :=
  .split 2 true packedTree1 packedTree2

private theorem packedTree3OK : packedTree3.checkList model ((((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree1OK,packedTree2OK⟩

private def packedTree4 : ClippedChartTree 740 51 4 :=
  .split 0 false packedTree0 packedTree3

private theorem packedTree4OK : packedTree4.checkList model (((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree0OK,packedTree3OK⟩

private def packedTree5 : ClippedChartTree 740 51 4 :=
  .leaf (decodeClippedLeaf 16 3314222436928211314527302754075251476805198022723789332182489217580486107260965097907865758762582215539933585252163956821969170609875012436052584959451409012691608840620075566173749170892833506470485942328299027615206869199773190765962714519306369 (-5916679723263537410733/1550000000000000000000:ℚ) true)

private theorem packedTree5OK : packedTree5.checkList model ((((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 false true).bisect 0 false false)=true := by
  decide +kernel

private def packedTree6 : ClippedChartTree 740 51 4 :=
  .split 0 true
  (.split 1 false
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3314057455664860396592020463697737097917353996360501385603729467536242024948630070018664566059453237051004426113199282640862374743540346651869959818789180189014529527486190364085932441636654020917177174435850297250221020569892316467326233759731970 (-14790962568013017439191/3875000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3313522451694347450041304187271330027426574065868664331367497440516734080064138684534099748886215632539776524038042875455024936339352074609604865077123731307946770369777914062056660559043409327434482142439501501347741157307338739595150064582414594 (-7394287311182254188351/1937500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3299210678732220434369456228265584326815279409758027950606681093686146549599029917890498893567593193517523616935220136886029098458973710898617217681426125805126089186548174548043675975836443285341256813378102599449968190619866228966032151258923138 (-58898799274157013636087/15500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3314024271874284341817343815535224617273955972859285843772553723172777022129973544348118676074676812871057246627644397187727766628089935874503378228586542968230008931522298013670414090846304551151876963899446526798343215713849569728044931398258951 (-29581628576434205991321/7750000000000000000000:ℚ) true))

private theorem packedTree6OK : packedTree6.checkList model (((((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 false true).bisect 0 false true).bisect 2 true false)=true := by
  decide +kernel

private def packedTree7 : ClippedChartTree 740 51 4 :=
  .leaf (decodeClippedLeaf 16 3312721795070705871412970097415718344420915521414466196703467640990598397812732419691637456361594691109252383568995300922863089534063129715693063619174329458597714137601854788965253813891035728876899415814880447128625205909580221031085013752893700 (-1478500127206037646297/387500000000000000000:ℚ) true)

private theorem packedTree7OK : packedTree7.checkList model (((((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 false true).bisect 0 false true).bisect 2 true true)=true := by
  decide +kernel

private def packedTree8 : ClippedChartTree 740 51 4 :=
  .split 2 true packedTree6 packedTree7

private theorem packedTree8OK : packedTree8.checkList model ((((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 false true).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree6OK,packedTree7OK⟩

private def packedTree9 : ClippedChartTree 740 51 4 :=
  .split 0 false packedTree5 packedTree8

private theorem packedTree9OK : packedTree9.checkList model (((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree5OK,packedTree8OK⟩

private def packedTree10 : ClippedChartTree 740 51 4 :=
  .split 1 false packedTree4 packedTree9

private theorem packedTree10OK : packedTree10.checkList model ((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree4OK,packedTree9OK⟩

private def packedTree11 : ClippedChartTree 740 51 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 3303667126362551063052860408705490910115587329012944768843226457492467511327361053916309167136790869509080609585051298323796808140572643298368909456872322360518082619830690475308158582313918717827886908429207888781837633345217101802338462825206017 (-29489178940537024478079/7750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3303667126362551063052860408705490910115587329012944768843226457492467511327361053916309167136790869509080609585051298323796808140572643298368909456872322360392777129616556515560289543557716540174752735819079601056864570281992148197523444103401729 (-58978357896868185993681/15500000000000000000000:ℚ) true))

private theorem packedTree11OK : packedTree11.checkList model ((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 2 false true)=true := by
  decide +kernel

private def packedTree12 : ClippedChartTree 740 51 4 :=
  .split 2 false packedTree10 packedTree11

private theorem packedTree12OK : packedTree12.checkList model (((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree10OK,packedTree11OK⟩

private def packedTree13 : ClippedChartTree 740 51 4 :=
  .split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3313159279330137513027579941162287579752406092413858431984023734707415573828680707390811409502917681063761868335002331583942687634897113892123475037478298670029820848841181342023187179680785768558727995530800025340721769442366229014176004292759818 (-29573908381081933862343/7750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3313163915683922959528217769990531373665821885348282369986213995202998312538096955939214557403350946601220527156036754669508278516583926893054010167469255855516855922308343775838365869763380342723929800684669387592405732916141336808943028840063104 (-7393487305369214961387/1937500000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3294709795036957322638334708325778668383087915943227515013928515995980819054920853713757336770015994810037067289279370951652920793724270187042641629237191423905429660294279337753020389975328355270764876345372711682161284364064236736363907567931520 (-14704612427587330572777/3875000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3295498991010793106816142110547490552866267862004763621528217523249997562576495612388173284842096696131599350485381656209614890167774487589939069572317433410308173096290969718983929937611252236286957826279758237326052553506862714810048379076759818 (-14708134439394365028609/3875000000000000000000:ℚ) true)))

private theorem packedTree13OK : packedTree13.checkList model (((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false true)=true := by
  decide +kernel

private def packedTree14 : ClippedChartTree 740 51 4 :=
  .split 0 false packedTree12 packedTree13

private theorem packedTree14OK : packedTree14.checkList model ((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree12OK,packedTree13OK⟩

private def packedTree15 : ClippedChartTree 740 51 4 :=
  .split 0 false
  (.leaf (decodeClippedLeaf 16 3302528432663479918169557058920364998499021204885249480454068206114356553321603910327076200407739337542098327117291113292315508611496438826524859303627271389222643841250194479384618098155744593671660445945158553027398760040017679546880626155606273 (-2947901472444632404347/775000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3296032796822462759910409302959531039024236768304517185649498802611973524750346978759098703990646018765577608072535311064441387048821593109061694207477257712479853985302194227842778109692503314631657427152384572923213656897196019442799925256540426 (-58842068258547982218309/15500000000000000000000:ℚ) true))

private theorem packedTree15OK : packedTree15.checkList model ((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 1 true false).bisect 0 true false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree16 : ClippedChartTree 740 51 4 :=
  .split 2 true packedTree14 packedTree15

private theorem packedTree16OK : packedTree16.checkList model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 1 true false).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree14OK,packedTree15OK⟩

private def packedTree17 : ClippedChartTree 740 51 4 :=
  .split 2 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3313325354564606660754022800442235623366042256399895536768776878631225058596794424083512826380025852335012582786377160743544004273502299261513959891491164520273028249870347626823323367414951931415916592222963763208893678253843945483325174126100610 (-29575390328895276258441/7750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3306673358994524638155771255938461121067554969428579591264816462964290537179046441635776289703022043610140374063109571995311011208211225647826050644692316335211507033453326884616069142583551266520182308348048282104150639132237821166681750946984066 (-59032026921902565245169/15500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3298592428769021161343780808503749192571871948928403070582694817184695565265811105065197665255461970105705313103368691283913609170199831130588383263682506359433990809685956636384154299419704212157758382842198293026290801376354224520232729250177154 (-588877621545030512163/155000000000000000000:ℚ) true))

private theorem packedTree17OK : packedTree17.checkList model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 1 true false).bisect 0 true true)=true := by
  decide +kernel

private def packedTree18 : ClippedChartTree 740 51 4 :=
  .split 0 true packedTree16 packedTree17

private theorem packedTree18OK : packedTree18.checkList model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree16OK,packedTree17OK⟩

private def packedTree19 : ClippedChartTree 740 51 4 :=
  .split 0 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3312771336334187201016528097788516756360127363878303355654148437989584256238834908310565111598796695239297921397760775251521329110400525298804490847062206417283711073987066374742249801312388625137542298716999678680069309637791651536224947914977549 (-59140890101040259010769/15500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3300636617990532703488619208554947668681012838313560830151709672732366645467538105095202751946850957656100377407971886086850817455083599586970049939362803659837635347825865403729263152977612819311989451226389423753829014273093414423681610593435917 (-29462127728895410780493/7750000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3303719220225307828658269638415444969743963741676696392646050946131858898108908381145327382771621173758124482764699773079178161457046568342140496470072376645855269605920024281954899992270202408793733679699742613549037622762521281736086327338225935 (-58979289129123156003147/15500000000000000000000:ℚ) true))

private theorem packedTree19OK : packedTree19.checkList model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree20 : ClippedChartTree 740 51 4 :=
  .split 1 true packedTree18 packedTree19

private theorem packedTree20OK : packedTree20.checkList model (((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 1 true false).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree18OK,packedTree19OK⟩

private def packedTree21 : ClippedChartTree 740 51 4 :=
  .leaf (decodeClippedLeaf 16 3301585742123031370198578448273633570486161444988898666406384687976781043032893218783635001849485459905627245647985573248660988534331077178218386912591224634209584796890465855509593336307652844355620591431562086013578803290522258623971357306572930 (-5894120099728612995033/1550000000000000000000:ℚ) true)

private theorem packedTree21OK : packedTree21.checkList model (((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 1 true false).bisect 0 true true)=true := by
  decide +kernel

private def packedTree22 : ClippedChartTree 740 51 4 :=
  .split 0 true packedTree20 packedTree21

private theorem packedTree22OK : packedTree22.checkList model ((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree20OK,packedTree21OK⟩

private def packedTree23 : ClippedChartTree 740 51 4 :=
  .leaf (decodeClippedLeaf 16 3301418182213473999174497588683878528607324667933667478327048387885103271733346972230028331565478982950510994598210223821791131235344631624291075153813276251092577770864060314108734005458442841051875263683438420265512735465389584074603314253680917 (-14734552463948205114327/3875000000000000000000:ℚ) true)

private theorem packedTree23OK : packedTree23.checkList model ((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree24 : ClippedChartTree 740 51 4 :=
  .split 1 true packedTree22 packedTree23

private theorem packedTree24OK : packedTree24.checkList model (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree22OK,packedTree23OK⟩

private def packedTree25 : ClippedChartTree 740 51 4 :=
  .leaf (decodeClippedLeaf 16 3314091707379623176005903669242689292215209615764372286623799042341014032415810596488304771921265263704112160239009477095717823142944379785120457148233717478317590909496790341422866035843030270338269315700791240326648475422955390369238742100103445 (-29582231337092661637347/7750000000000000000000:ℚ) true)

private theorem packedTree25OK : packedTree25.checkList model (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 2 false true)=true := by
  decide +kernel

private def packedTree26 : ClippedChartTree 740 51 4 :=
  .split 2 false packedTree24 packedTree25

private theorem packedTree26OK : packedTree26.checkList model ((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree24OK,packedTree25OK⟩

private def packedTree27 : ClippedChartTree 740 51 4 :=
  .leaf (decodeClippedLeaf 16 3297473218174621465636179773962989865914896136750686588034268676771600252430426078083340559901749391195678916675566238044103876933607763091655791280045079575860699628654799161808299617981331658424534192598247447490131710512579767505325661992014101 (-14716945679114791082451/3875000000000000000000:ℚ) true)

private theorem packedTree27OK : packedTree27.checkList model ((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree28 : ClippedChartTree 740 51 4 :=
  .split 2 true packedTree26 packedTree27

private theorem packedTree28OK : packedTree28.checkList model (((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree26OK,packedTree27OK⟩

private def packedTree29 : ClippedChartTree 740 51 4 :=
  .split 2 true
  (.split 1 false
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3312893913193254010953697940834084954048915785138648743139292419307149435478657542357659068032035971142175225346924352129570786215552262737042262674552317268889337899810373791012785656859728371259252886736767838396207824961912055687457638315479309 (-59143079050068657845439/15500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3309297405002382572825400225924277547312864854941139787435307912291943118518627456604849612118414428420606453517870756258529859810562052569041633949360962592274125117044604303235142401094529765402656342088192140585808559887541283933874583583846529 (-59078873368162781599287/15500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3290962839770443586641542431916562916079383545765677033342315302979707535513712517427441669555846876623509585668763787895334066645658680007704664711889393314647995950652597986413905492097241804985951959930801551157141039949547602386554090141798675 (-58751556461336100830043/15500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3311464171082960426549924203078877591246111956190292587981271644008276832800302551974631166684981384500050856329977656596629447089835692933654408409702142906624389503532077850120194632796156921612506835886670397743366574889055225191266101930512659 (-5911755493582884971259/1550000000000000000000:ℚ) true))

private theorem packedTree29OK : packedTree29.checkList model ((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false true).bisect 2 false false).bisect 1 true false).bisect 0 true false)=true := by
  decide +kernel

private def packedTree30 : ClippedChartTree 740 51 4 :=
  .leaf (decodeClippedLeaf 16 3272425290802272948082874035248819473430699795865382404314580671411934398018930806277717714026503507730964080664447078288617769986190535958707590103825508121070360462643914909619608311537975594637544290470543738754210939477350437958186439895974018 (-29383157032109948737347/7750000000000000000000:ℚ) true)

private theorem packedTree30OK : packedTree30.checkList model ((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false true).bisect 2 false false).bisect 1 true false).bisect 0 true true)=true := by
  decide +kernel

private def packedTree31 : ClippedChartTree 740 51 4 :=
  .split 0 true packedTree29 packedTree30

private theorem packedTree31OK : packedTree31.checkList model (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false true).bisect 2 false false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree29OK,packedTree30OK⟩

private def packedTree32 : ClippedChartTree 740 51 4 :=
  .leaf (decodeClippedLeaf 16 2883166820629497120344600958663589369820562291113916422218511922086995556344051283435646743303438565492974729850689642231955271676807939197666939431266265676308408365344767537361295083413796407540780287845438847244172789146574001386382643937431829 (-1907008837540091383599/500000000000000000000:ℚ) true)

private theorem packedTree32OK : packedTree32.checkList model (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false true).bisect 2 false false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree33 : ClippedChartTree 740 51 4 :=
  .split 1 true packedTree31 packedTree32

private theorem packedTree33OK : packedTree33.checkList model ((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false true).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree31OK,packedTree32OK⟩

private def packedTree34 : ClippedChartTree 740 51 4 :=
  .split 2 true
  (.split 0 true
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 3313992624852659688512894907612195669733557383357871620493441547050040597984995702126405262665050496588742454610514149436983693244960652890019148394293926318265094019709138064350898245169193591337716962823740135671023247114275581873007679882416403 (-59162693263386991311747/15500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3302927680027648214869827022166585874586224114516559271213081899844003069307005227292830832645459548710236450627374116414515908301861358667142938057746860382687378445876119393837925999068774565369937100042922324589447170801785039144766166094336275 (-1842661169988240459777/484375000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3268554169813878226579694681461716079176979792672113930222018883528134874408874914210513062281357327055529319646228035695229457286310486111447021294287489566129508375734883018804524366048315622216898795677689978398923720351272593623431725716234370 (-58867817394343498418841/15500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3022981617023464452821651731887267891659625356663879236758745245410225874390727879521729005688969734863728983350156515436397119492303577686362586603209005513431463839912508688119782557214976362378065914448801247834020374141274495565757184775282818 (-29447086412744980524273/7750000000000000000000:ℚ) true))

private theorem packedTree34OK : packedTree34.checkList model (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false true).bisect 2 false true).bisect 1 true false)=true := by
  decide +kernel

private def packedTree35 : ClippedChartTree 740 51 4 :=
  .split 2 true
  (.leaf (decodeClippedLeaf 16 3191238542464636152902776031847639737335776147463706641420287801162886837644007280793150821430577622413668636104542411468000593068106133732835532755016040220155315474980991815293433550922232737495370647246229498520257795009598838835286369290965269 (-58752480206416574665803/15500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2644354071658140687855936768178316616363296931636202411812546980101016899176887197807672063893028174371218744568280637574568461953229279244148103230986509303276729121918389802077993190608040386640463825396939836488713386201346100498296653675516181 (-29581437588039515172753/7750000000000000000000:ℚ) true))

private theorem packedTree35OK : packedTree35.checkList model (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false true).bisect 2 false true).bisect 1 true true)=true := by
  decide +kernel

private def packedTree36 : ClippedChartTree 740 51 4 :=
  .split 1 true packedTree34 packedTree35

private theorem packedTree36OK : packedTree36.checkList model ((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false true).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree34OK,packedTree35OK⟩

private def packedTree37 : ClippedChartTree 740 51 4 :=
  .split 2 false packedTree33 packedTree36

private theorem packedTree37OK : packedTree37.checkList model (((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree33OK,packedTree36OK⟩

private def packedTree38 : ClippedChartTree 740 51 4 :=
  .split 1 false packedTree28 packedTree37

private theorem packedTree38OK : packedTree38.checkList model ((tailRatioRanges (1:ℚ)).bisect 0 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree28OK,packedTree37OK⟩

private def packedTree39 : ClippedChartTree 740 51 4 :=
  .split 2 true
  (.split 0 false
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 3313248542163971493908099559856904307756815598314113472586053586786540875925470119841053141869010554732007422660204331927451035908981913853374372560663883609303978457674383805628352095271149146991617223060081808409708509930837023833260218721779840 (-1478735212387000931169/387500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3302355428945264065419622216662335034457280144678183634394400541321163608180010648962582367886065845833078348179632274343892786626939981722028206609275013288009408454158738210036241252528838274577838793109029472939547925803574400717106972551041152 (-58954940579915405008527/15500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3310985089874116930057490932609222113328226322280432266802484294913829057924584546380732265218133184088620208909457298519272501627005537870247306831878188518170131989742094059575172119271427901292271827760396621481496387684559763305454298891141249 (-29554501394290708187349/7750000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3300588952106109750067226516392922255604688533643168152982629704331903919479417633193648965176374335641845145770720040940189215502410237225857944935577708619423418936040739693663227722578797595444204124104988737837816900899299987584132736235360534 (-7365425622812874533931/1937500000000000000000:ℚ) true))

private theorem packedTree39OK : packedTree39.checkList model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false)=true := by
  decide +kernel

private def packedTree40 : ClippedChartTree 740 51 4 :=
  .leaf (decodeClippedLeaf 16 3276505985400538472217515624004089921991669618831936144927288062156129578029059500058183430009857299837961877941047885574490222541916443536005366560512975934031445819748997783798076540270537661582761836945086249860038091280787901674969678792380694 (-58493467183936914194361/15500000000000000000000:ℚ) true)

private theorem packedTree40OK : packedTree40.checkList model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree41 : ClippedChartTree 740 51 4 :=
  .split 1 true packedTree39 packedTree40

private theorem packedTree41OK : packedTree41.checkList model (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 false false).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree39OK,packedTree40OK⟩

private def packedTree42 : ClippedChartTree 740 51 4 :=
  .leaf (decodeClippedLeaf 16 3290774989301342955474442400857470798776691612283751980663117769855673201946348821372316525162005615193702994021490203906274027207956169078438468104578428619917207446026589465270624363981221989549341707892219894937956271360025148564077879881126170 (-58748203706058192590013/15500000000000000000000:ℚ) true)

private theorem packedTree42OK : packedTree42.checkList model (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 false false).bisect 0 true true)=true := by
  decide +kernel

private def packedTree43 : ClippedChartTree 740 51 4 :=
  .split 0 true packedTree41 packedTree42

private theorem packedTree43OK : packedTree43.checkList model ((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree41OK,packedTree42OK⟩

private def packedTree44 : ClippedChartTree 740 51 4 :=
  .split 2 true
  (.leaf (decodeClippedLeaf 16 3287264462030950928622617228064008680926708087008670349377522836945458070494043802267875398771279118179862746406580753300069820460014688579226677441714568697412831668752723646651869667623344176291116409518630681187919596122803841370971348813689110 (-58685531271172901334363/15500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3041273178771697285410598715644410262412603000556255421758168231505688678593094807550617094159310526472083640703549349851161770894048285251589031364617234799321831837372926051972753762438276242075001068649913127657524124402124798548553311262888222 (-475742035679795527917/125000000000000000000:ℚ) true))

private theorem packedTree44OK : packedTree44.checkList model (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 false true).bisect 0 true false)=true := by
  decide +kernel

private def packedTree45 : ClippedChartTree 740 51 4 :=
  .leaf (decodeClippedLeaf 16 3246279224803009488057138087601588374357036340369575965077330584100166490559855885665279012196554668608280853089781273190145436352975792197793139548245160336594550948941585977472601787135998281466614000536521373960306073108360157738480452386705696 (-14696161850476113844527/3875000000000000000000:ℚ) true)

private theorem packedTree45OK : packedTree45.checkList model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 0 false false)=true := by
  decide +kernel

private def packedTree46 : ClippedChartTree 740 51 4 :=
  .split 1 true
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 2733843826358212878215496755955096664059965024075977157351322463175046127105850785887988796712860932192795813118326970642399466947703144177911077979824780859564219532680945262805242797032165384318132522171393568173659063162113515148136689753866529 (-11827697491194798314301/3100000000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2378581915208298290739829715021511367806813633792739185776259364589988606348502374024520839140214380891484431145286239305627155675414989428690370810025296172477930810157912198580601535909269569617033597928077422009585739156310943336021179250040961 (-11760404921833531756257/3100000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2097061341249218842632044493093351190384174912826318657609152500110516609432962630103855020081833876093954325299590290758513113068416419472297603076534162780510483975864175872872830995696561554761992754440594852229915829300088416212780027157778721 (-29548198176526645216611/7750000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 2348672953220517506058908997846020281137985903084917506456687581521812633800141415419357133099824519523562420090868630589880659568841490995135837771499091068130356503490332847577351544848085515232975778682265266389566778383685961220687019092697377 (-58132356816268785475707/15500000000000000000000:ℚ) true))

private theorem packedTree46OK : packedTree46.checkList model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 0 false true)=true := by
  decide +kernel

private def packedTree47 : ClippedChartTree 740 51 4 :=
  .split 0 false packedTree45 packedTree46

private theorem packedTree47OK : packedTree47.checkList model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 false true).bisect 0 true true).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree45OK,packedTree46OK⟩

private def packedTree48 : ClippedChartTree 740 51 4 :=
  .split 1 true
  (.split 2 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3023680404098485285931327494677264758184863042085625260315445379246018479981196874737590202859213340539266679849441501547896961304378097750534651856387378952878987035299894046561527500953192487865035750116148886308657758338512981892942148506529920 (-58342865051419066473807/15500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2567292245608250411171487500503585365670291904728289374726314789957178262601757160262442494160776480030588840602927183998953279213658369423912043668884548667212387399541607314997146131425853523003802680522054645230986825447297513677829930274865281 (-5912690658952786090431/1550000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2071859372324698559361184456902072075708606024004024609506751035431023195767121554760951151537289232634061575064647339166950651635433738044105277678516222998258670760881439906878544944766738451193396524865805718681617714374877777183383915632021786 (-11635579994548531774053/3100000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1914146453080969250389908061086158040263035574981598739316541507582615156759330312367538291999617766586199539897190969506630827009259198563659696686433742811580776031960005442723982639137657683328083863621775677362111322620689344092136685406015770 (-28535969538077883950583/7750000000000000000000:ℚ) true))

private theorem packedTree48OK : packedTree48.checkList model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 false true).bisect 0 true true).bisect 2 true true)=true := by
  decide +kernel

private def packedTree49 : ClippedChartTree 740 51 4 :=
  .split 2 true packedTree47 packedTree48

private theorem packedTree49OK : packedTree49.checkList model (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 false true).bisect 0 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree47OK,packedTree48OK⟩

private def packedTree50 : ClippedChartTree 740 51 4 :=
  .split 0 true packedTree44 packedTree49

private theorem packedTree50OK : packedTree50.checkList model ((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree44OK,packedTree49OK⟩

private def packedTree51 : ClippedChartTree 740 51 4 :=
  .split 2 false packedTree43 packedTree50

private theorem packedTree51OK : packedTree51.checkList model (((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree43OK,packedTree50OK⟩

private def packedTree52 : ClippedChartTree 740 51 4 :=
  .split 1 false
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3306908562784871856260461890399197240546478555344193057235616131174625161743692439711205133428810602947779147734177747866121221551650856120796176261147900278157504647859865377225810496039636677149804342744948752324496740228956732961330058754543899 (-29518113189687562620381/7750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3304685665567173224789773162183386251443186376892554220990271764704267999404281177041279257888842345252202919616347177838326155018374351482108667642880238603841947805861258187223555345947257151977097454965621009718814811875734537555453245333049628 (-3687283895136713288217/968750000000000000000:ℚ) true)))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3284740071582546745220280019147405435658129314919781833101553745966416430658588635467557143193153826210303829340854412688528026242945832281546082552534168354831491395152475416729869195331006181811228421289877633982607734321805307217955450171969832 (-58784006946696429790179/15500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2969574467986490280429665606667139950453816012824940049878840516056308071083002825830610161037853825330800532947957634820644211172685668814768568310239593201162290728836045067074903671703245380514531021853779047655375323106496330581375363084833049 (-59125295748345226425093/15500000000000000000000:ℚ) true)))

private theorem packedTree52OK : packedTree52.checkList model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false false)=true := by
  decide +kernel

private def packedTree53 : ClippedChartTree 740 51 4 :=
  .split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3067876238181995196740030222645573478756158547140392748435531436451138032531444281046748614506849893801992701378894848171563943669479457214447678994195378467370914488294611034167176510154809081679942565827714448928796185259380607269873683593187625 (-476982824757173470059/125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2340508516533015174119504966616029516168733517702562067480030962635772644270674292464087837292096196078845195058701287843148627023439684675213940317552580225135057197642655037456902565448862728845254854289662470490245871893758292989699403028975747 (-2957809095905760668751/775000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2938119229917428505814171422584165480305475451775689614666261895107844953420216565991608480316519499527062572288207515070120537894050796968434216293908872838705915758755015384211353162931610277150096939409426511756144113773466145709188116979929378 (-11827857446022418710183/3100000000000000000000:ℚ) true))

private theorem packedTree53OK : packedTree53.checkList model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false true).bisect 0 true false)=true := by
  decide +kernel

private def packedTree54 : ClippedChartTree 740 51 4 :=
  .split 2 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3111322389486571685138931631121713823032374948014661298817061215253662220664000977758980394232746879533509312650221588306530385466726106931628972187999490653216842784539224058775708550368026517367235536600423856228093662200297072196080507900154148 (-14604761843481147736449/3875000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2294107236675830037012927241923281324685454860932007154757243347842006709284159268686094693611031034935491025394631363445766803006587632378624920274469047811793988483107245743053971401155525297597481305852477778290770385083117735086970834650681636 (-58816122973216678831749/15500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2959751987835161542492049158194549893749579808654736346645780059230835933488733977894615021220012541112292009551379481173131129296481153946606506395412386219397391503382812445175966860012453993505447708672650553751931230978074555525244847198327076 (-58866599143374904011993/15500000000000000000000:ℚ) true))

private theorem packedTree54OK : packedTree54.checkList model ((((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false true).bisect 0 true true).bisect 1 true false).bisect 0 false false)=true := by
  decide +kernel

private def packedTree55 : ClippedChartTree 740 51 4 :=
  .split 2 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2135813366674636058227332937526019402489410097376131839667600107831336443898429575750619555483630278411540387947360804057810263388538171041380710107718355669763929520978436706640352833487171079915637028637988280982997176860907654293173433630175363 (-29495347336282065832551/7750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1464743612741665734984521745193714392359322558567047407054100821899047253892658189112703129579117896150041035131984595280223024976875147917120201925024109943025940869739087829334796619577569074760029755121064169890883238503166817992474097419706669 (-58698599705976452566503/15500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2093132005369193633804334800793421465316937914247409373139125316641286749499261225837719271599913349732318448239455397844822353266558898650227434736509928967565208229727474491877391686668053132655189478595220442438927370793000849906639804842844291 (-29573839448706156425481/7750000000000000000000:ℚ) true))

private theorem packedTree55OK : packedTree55.checkList model ((((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false true).bisect 0 true true).bisect 1 true false).bisect 0 false true)=true := by
  decide +kernel

private def packedTree56 : ClippedChartTree 740 51 4 :=
  .split 0 false packedTree54 packedTree55

private theorem packedTree56OK : packedTree56.checkList model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false true).bisect 0 true true).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree54OK,packedTree55OK⟩

private def packedTree57 : ClippedChartTree 740 51 4 :=
  .split 0 false
  (.leaf (decodeClippedLeaf 16 2805095441566309719669929976276660541303464153203140056684071495640661644020830987626690846080843542041590916815281558934955489985869840119533371215966769808818116025355044994744840460423773960589897759019358565790583309113762871751206957165691008 (-2942258963620421715891/775000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2437245491279029496451601044006090870447311371257421929147931045370105124269182173590968938541194089538198531602899215735855712200665393530751259322148583162265388198522467266746209498318864299818721084363441736853351359648710996193938854023360641 (-5910038159306790998751/1550000000000000000000:ℚ) true))

private theorem packedTree57OK : packedTree57.checkList model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false true).bisect 0 true true).bisect 1 true true)=true := by
  decide +kernel

private def packedTree58 : ClippedChartTree 740 51 4 :=
  .split 1 true packedTree56 packedTree57

private theorem packedTree58OK : packedTree58.checkList model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false true).bisect 0 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree56OK,packedTree57OK⟩

private def packedTree59 : ClippedChartTree 740 51 4 :=
  .split 0 true packedTree53 packedTree58

private theorem packedTree59OK : packedTree59.checkList model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree53OK,packedTree58OK⟩

private def packedTree60 : ClippedChartTree 740 51 4 :=
  .split 2 false packedTree52 packedTree59

private theorem packedTree60OK : packedTree60.checkList model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 1 true false).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree52OK,packedTree59OK⟩

private def packedTree61 : ClippedChartTree 740 51 4 :=
  .leaf (decodeClippedLeaf 16 3263986163176453420250134749719133582176266596581573297225135681064141649940420395897651452997844086906022897473788046760160174978814898004816321362942049465183833091752591582632048075700024554026455731427037888994690352571804134081074662918869280 (-59051285728535557644657/15500000000000000000000:ℚ) true)

private theorem packedTree61OK : packedTree61.checkList model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 1 true false).bisect 0 true true).bisect 2 false false).bisect 0 false false)=true := by
  decide +kernel

private def packedTree62 : ClippedChartTree 740 51 4 :=
  .split 1 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3295977941984979729877211319889810028460769943894172149613060279240636648998817401518517218441874040821233941918127775954512149168857272457121247896707641442557940389580307746723760538137754530452728169148429771380242536091408243818753728754483329 (-5884108922163419172159/1550000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1355367703154372728799676636926468263969197202753543333806331885796015636974820918733640068560491768214761756223791183878231719390099345656457169560442686479466357175632687576833462456049151780066627983838672288961049324614827035750645224874074414 (-29526575156678530870701/7750000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2998294986636266878901789270041236832944241183284329744556464027056991323949623237919640294412040700961075737626341332408526225653356080457420523386828594567694912243242568325081776201839735916593031046618827238142723543472713687729015773251821697 (-58802064826045269972957/15500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1447814618067701773423980856895491430148639138226829816868904727230316659935478334510624305496742463580821018664208248939198014640783931363330381090019376515047734148424810911320425480640428708290169438127168229827856680217052864323754274700443937 (-29549684120703551484531/7750000000000000000000:ℚ) true)))

private theorem packedTree62OK : packedTree62.checkList model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 1 true false).bisect 0 true true).bisect 2 false false).bisect 0 false true)=true := by
  decide +kernel

private def packedTree63 : ClippedChartTree 740 51 4 :=
  .split 0 false packedTree61 packedTree62

private theorem packedTree63OK : packedTree63.checkList model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 1 true false).bisect 0 true true).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree61OK,packedTree62OK⟩

private def packedTree64 : ClippedChartTree 740 51 4 :=
  .split 0 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2548873132037057356669293807275153589371524197074969668201765131732366281601177612404166639197229698029191837380725154976097892942546677541318619893586033929216226127408882945337473351428602478670322679048953206471470820464455441899536436507119919 (-3679465660830991168809/968750000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1627395212503266862115205087833271479536900476224438795827104452660010752548632559854945719745485378212941770489205406170360402103175305169596991477924047850709375105839268472530417592381880867447345281912960137105586256200347023287776987212476719 (-58907639480406810759603/15500000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1818489748766943895504980838008341644905445275444451918635940594739367117297608973060635484794890596704836850227696575495287019108607346475335604965822088250584848048637019141479688544369192198972773056878528523184913803291691154462345317177721136 (-14750442082898764949871/3875000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 870401502729001183874686272588380894746215014008826780165328384372589210333653309725043321856124236991059483542299326581390855710755268097988100973800975754858221732890689677136167136187325212446482433505501095264649678121525893322595293395087664 (-14704030708127354034669/3875000000000000000000:ℚ) true)))

private theorem packedTree64OK : packedTree64.checkList model ((((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 1 true false).bisect 0 true true).bisect 2 false true).bisect 0 true false).bisect 1 true false).bisect 2 true false)=true := by
  decide +kernel

private def packedTree65 : ClippedChartTree 740 51 4 :=
  .split 0 false
  (.leaf (decodeClippedLeaf 16 2454897679002716121467352567075662888655152888848291735331010047164319922573797911441627949059186150386678535288775243963030265726190036353607963149547587026492902140527511702961548912077618932008646815443697835558340608592040115333448930286915887 (-11832891274174955134977/3100000000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 1699310425382091893947737343987654839706656403729523829352699497529039158385932302416826646752892023957593797000007291470072567569411940661988179567644394543694945135207020837711754402062166333642014745252284010212048835351669578846926623666692400 (-14785956198914686121343/3875000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1138654264735600494381724820169832861607572995998332128414365379167988595351544985673080641941113578199983252921759943062524643790059560560460288265179087731836940695014157179138325644588260606760809251247971607286488800415566620640364528524222768 (-588836511205461261711/155000000000000000000:ℚ) true)))

private theorem packedTree65OK : packedTree65.checkList model ((((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 1 true false).bisect 0 true true).bisect 2 false true).bisect 0 true false).bisect 1 true false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree66 : ClippedChartTree 740 51 4 :=
  .split 2 true packedTree64 packedTree65

private theorem packedTree66OK : packedTree66.checkList model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 1 true false).bisect 0 true true).bisect 2 false true).bisect 0 true false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree64OK,packedTree65OK⟩

private def packedTree67 : ClippedChartTree 740 51 4 :=
  .split 0 false
  (.leaf (decodeClippedLeaf 16 2352333901519619885927622777319123219959438292969559237161616141635360303999549309277986815632309533574425062130772991774516264253219749592502430447953374439495613083142547272652494582938477118442371312441767414848071767888914155186670651130269999 (-11821227104594334843843/3100000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2350698857496201363245381034506670376204920320780039326003792950397298718705446292091948919740685118491820534720961714008552723500586284996460847950725344178513040394070062457338791608193198419576503611544775762383682013713362951221119668488962353 (-58724876003470646663853/15500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1626560069742479752576373162576548663761811705948521020763812823682137822941952642498642980743348898208571555585985339272142277610652793280901038547614062190966502491072901974326517404813464188950888434550166584525396832245144471583059866800378161 (-3654954684944029744191/968750000000000000000:ℚ) true)))

private theorem packedTree67OK : packedTree67.checkList model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 1 true false).bisect 0 true true).bisect 2 false true).bisect 0 true false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree68 : ClippedChartTree 740 51 4 :=
  .split 1 true packedTree66 packedTree67

private theorem packedTree68OK : packedTree68.checkList model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 1 true false).bisect 0 true true).bisect 2 false true).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree66OK,packedTree67OK⟩

private def packedTree69 : ClippedChartTree 740 51 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 1292952457322548250377181578418600401454505120410629729165612811906850473732099068791191646353089276299476718708203192707616088261675651652027408683484141303841709618005260870637549614262884988658912853899081825882277402801388874093572875603534119 (-2364564288450268995417/620000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 605408175574305025791656563881347661396704384577275808831806035604110717421155240826452206194275093889757783133508497111143516936313117539140640401798792287828187128580853889644828572277208851704814229843319176459013958209853455309253651757617447 (-14667759371701756841799/3875000000000000000000:ℚ) true))

private theorem packedTree69OK : packedTree69.checkList model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 1 true false).bisect 0 true true).bisect 2 false true).bisect 0 true true)=true := by
  decide +kernel

private def packedTree70 : ClippedChartTree 740 51 4 :=
  .split 0 true packedTree68 packedTree69

private theorem packedTree70OK : packedTree70.checkList model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 1 true false).bisect 0 true true).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree68OK,packedTree69OK⟩

private def packedTree71 : ClippedChartTree 740 51 4 :=
  .split 2 false packedTree63 packedTree70

private theorem packedTree71OK : packedTree71.checkList model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 1 true false).bisect 0 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree63OK,packedTree70OK⟩

private def packedTree72 : ClippedChartTree 740 51 4 :=
  .split 0 true packedTree60 packedTree71

private theorem packedTree72OK : packedTree72.checkList model (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree60OK,packedTree71OK⟩

private def packedTree73 : ClippedChartTree 740 51 4 :=
  .split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3232022671335404526652262300880170021331369207233227276444752449777710381790495911821323482194179267434979923589316987026215176540674012952244810350198747019125679437145944122667798636903961205253096312243493131174502802474236909063916231598821662 (-58404344091117861805797/15500000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3063194276219790421851632724636710156432000369269533375335058175458862958788633203681742150455804273564641131478778552820374995631240090029613447693301693841552792591263691576850667170588228450767466917572130507438486146615766419542016582008459560 (-58706122976726110649877/15500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1411136345130910817639524258475180433416474316401307709396946703137844693678790072774005576797168383951955140130778191149071100487959394392377374917223863825349947914003775077397759587179441110498857694344750702378939015638133740821499744386306335 (-476571676377514270719/125000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 2057213651655368272486446857545860290141244945418919531309555772943072209446997052553272257143293845791645929770547895091145227775831960646672695408605496462312724522585702321936098958984262959025437033458716708688754690796766888193847287783674134 (-59020845758979906413409/15500000000000000000000:ℚ) true))

private theorem packedTree73OK : packedTree73.checkList model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 1 true true).bisect 0 true false)=true := by
  decide +kernel

private def packedTree74 : ClippedChartTree 740 51 4 :=
  .split 2 false
  (.split 1 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2850604770305371189586490967068232490162493600163873471260136668752469020462171184428768571339655277683871408912739976028165077167879632079778017661025740376000309225764975302130300306539026944925287063681648103444388962476379525513352655984415014 (-59156944440463569080901/15500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2380723077155331127488232411009538280023574174514725979730041934232171160246135631398027498333588123619331305209095543338966363653347206155711660254332110797109385634312307560315076956604163469317486552577230965049663371389546216258731109209624871 (-29313446868172854217461/7750000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2395097727409805936875350654739423187870487332614226541278602125462930621638625495511149157709940508575980652222191542277179300604882111353208482245316100085480055029157666682511031272566953978717938794668499387600348084972715548145623077348725018 (-14663036291715997198563/3875000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1903933216865101591024637275259150795860907045919948531623545266530041168090328736408653323549670646083976916929025354609461049828256750638888788096439856772275889518795396564460396325683299752510815522223945142793675302779704357095350526043246874 (-59027981088559229462607/15500000000000000000000:ℚ) true))

private theorem packedTree74OK : packedTree74.checkList model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 1 true true).bisect 0 true true)=true := by
  decide +kernel

private def packedTree75 : ClippedChartTree 740 51 4 :=
  .split 0 true packedTree73 packedTree74

private theorem packedTree75OK : packedTree75.checkList model (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 1 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree73OK,packedTree74OK⟩

private def packedTree76 : ClippedChartTree 740 51 4 :=
  .split 1 true packedTree72 packedTree75

private theorem packedTree76OK : packedTree76.checkList model ((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree72OK,packedTree75OK⟩

private def packedTree77 : ClippedChartTree 740 51 4 :=
  .split 2 false
  (.leaf (decodeClippedLeaf 16 2592152661121605435999142152907941575593258773261364228652155227239390639726727502929582503494058024429886081284064251661565074195666061253694489279783143296607066529164269922345970394370122208180874199926146709711469160294120423335375878488695062 (-5912788024879332520329/1550000000000000000000:ℚ) true))
  (.split 1 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2524316892588339456829318004198502918362851149928878420092127826582832888069119926453427097029048709343258053331457238044451058316407627482461301587457837807159878442999486628269419031774745801033572978391570717426381226358672207437740058900275483 (-58879511416351319828751/15500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2365988406215343654061969805602654813471446212183133502383171241924300507196146955855191546276142555267642835455032147171297996899467110577774488461389315711752801528472062681627545491229554930865285470749599324504718854331426668189513023463338268 (-59010593165537998686183/15500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2378982725388349512514824350516612999729048639289160579345531568467820851502028989363903855508300461908214457382066969395949965709021095222756612716142134462763802563787931841210189933568313115120650802735077506860981532711929147433479482089427222 (-14706045688645923585933/3875000000000000000000:ℚ) true)))

private theorem packedTree77OK : packedTree77.checkList model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 2 true true).bisect 0 true false).bisect 1 true false)=true := by
  decide +kernel

private def packedTree78 : ClippedChartTree 740 51 4 :=
  .leaf (decodeClippedLeaf 16 2188007666398905197073014485003965389897447902929304787790176341172438665771017589895336879923809299813934273490990292285796444369065856128053750173082462215768580312746974043209735364662288765609833678975220747386979463270322875991410625174503554 (-29336932631739630353127/7750000000000000000000:ℚ) true)

private theorem packedTree78OK : packedTree78.checkList model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 2 true true).bisect 0 true false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree79 : ClippedChartTree 740 51 4 :=
  .split 1 true packedTree77 packedTree78

private theorem packedTree79OK : packedTree79.checkList model (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 2 true true).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree77OK,packedTree78OK⟩

private def packedTree80 : ClippedChartTree 740 51 4 :=
  .leaf (decodeClippedLeaf 16 1789841901055713212208388526029090541238203498668454311304987304667941422970399198648234156114759883897029593624193406372995152257947984463200242339087787902312778554055055703897313104803228739532675386910121817447103041576071565352696229036314906 (-29574060758065827792297/7750000000000000000000:ℚ) true)

private theorem packedTree80OK : packedTree80.checkList model (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 2 true true).bisect 0 true true)=true := by
  decide +kernel

private def packedTree81 : ClippedChartTree 740 51 4 :=
  .split 0 true packedTree79 packedTree80

private theorem packedTree81OK : packedTree81.checkList model ((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 2 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree79OK,packedTree80OK⟩

private def packedTree82 : ClippedChartTree 740 51 4 :=
  .split 2 true packedTree76 packedTree81

private theorem packedTree82OK : packedTree82.checkList model (((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree76OK,packedTree81OK⟩

private def packedTree83 : ClippedChartTree 740 51 4 :=
  .split 1 false packedTree51 packedTree82

private theorem packedTree83OK : packedTree83.checkList model ((tailRatioRanges (1:ℚ)).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree51OK,packedTree82OK⟩

private def packedTree84 : ClippedChartTree 740 51 4 :=
  .split 0 false packedTree38 packedTree83

private theorem packedTree84OK : packedTree84.checkList model (tailRatioRanges (1:ℚ))=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree38OK,packedTree83OK⟩

private theorem tree_checked : tree.check model (tailRatioRanges (1:ℚ))=true := by
  rw [show tree=packedTree84 from rfl]
  apply ClippedChartTree.check_of_checkList
  exact packedTree84OK

private theorem numeric310Positive0TailsG1S1Grouped4Support16Direct (p : ℝ) (hL : (25/8 : ℝ)≤p) (hU : p≤(63/20 : ℝ)) (X : Matrix3)
    (chart : ChartFacts model.core.parameters p X model.core.orders model.core.signs)
    (mainPos : ∀ i,0<signedPair X model.core.signs i (model.core.orders i 0))
    (bank : ∀ j,(model.bank j).eval (chartPoint p X)≤(model.bank j).bound)
    (ranges : (tailRatioRanges (1:ℚ)).Contains X model.core.orders model.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(25/8 : ℝ) by norm_num).trans_le hL
  have hCore : ClippedRowsHold model p (25/8:ℚ) X := by
    refine ⟨chart, by norm_num, by simpa using hL, cap_checked, mainPos, bank, ?_, ?_⟩
    · simp only [model,asRow,Row.eval]
      simp
    · intro j
      apply lpSupportRow_of_norm_support
      intro x
      have h := support_checked j
      have power (i : Fin 3) :
          (directSupportCoeff j i).natAbs^63 * (100000000:ℕ)^43 ≤
            (directSupportUpper j i)^43 * (100000000:ℕ)^63 := by
        have H := Nat.mul_le_mul_right ((100000000:ℕ)^43) (h.1 i).2
        convert H using 1
        rw [show (63:ℕ)=20+43 from rfl, pow_add]
        ac_rfl
      have bound := integer_support_interval (b := (63/20:ℝ)) (m := 63) (n := 43) (D := 100000000)
        (by norm_num) (by norm_num) pPositive (by norm_num) hU (by norm_num)
        (directSupportCoeff j) (directSupportUpper j) (fun i => (h.1 i).1) power h.2 x
      change (∑ i : Fin 3, (((directSupportCoeff j i : ℚ)/100000000 : ℚ) : ℝ)*x i) ≤ lpNorm p x
      norm_num only [Nat.cast_ofNat] at bound
      simpa only [Rat.cast_div, Rat.cast_intCast, Rat.cast_ofNat] using bound
  exact tree.sound_of_rows hCore ranges tree_checked




private theorem physical310Positive0TailsG1S1Grouped4Support16Direct (p K : ℝ) (hL : (25/8 : ℝ)≤p) (hU : p≤(63/20 : ℝ)) (X : Matrix3)
    (ordered : OrderedChart p (model.core.parameters.k:ℝ) (model.core.parameters.A:ℝ)
      (model.core.parameters.d:ℝ) X model.core.orders model.core.signs)
    (failure : tripleDeficit p K X<0) (cut : SmallRowCutAt p K)
    (hEscape : (1/4 : ℝ)*pair X 1 1≤pair X 1 0) : False := by
  have hA : (model.core.parameters.A:ℝ)≤3*(401523/500000) := by
    change (((36981639/15500000:ℚ):ℚ):ℝ)≤3*(401523/500000)
    norm_num
  have hk : (1:ℝ)<model.core.parameters.k := by
    change (1:ℝ)<(((3522239/3100000:ℚ):ℚ):ℝ)
    norm_num
  have hd : (0:ℝ)<model.core.parameters.d := by
    change (0:ℝ)<(((877/1250:ℚ):ℚ):ℝ)
    norm_num
  have firstEq : (1:ℝ)+(model.core.parameters.firstTail:ℝ)=(12483305489017/10000000000000 : ℝ) := by
    change (1:ℝ)+(((2483305489017/10000000000000:ℚ):ℚ):ℝ)=(12483305489017/10000000000000 : ℝ)
    norm_num
  have secondEq : (1:ℝ)+(model.core.parameters.firstTail:ℝ)+(model.core.parameters.secondTail:ℝ)=(568510896141/400000000000 : ℝ) := by
    change (1:ℝ)+(((2483305489017/10000000000000:ℚ):ℚ):ℝ)+(((432366728627/2500000000000:ℚ):ℚ):ℝ)=(568510896141/400000000000 : ℝ)
    norm_num
  have chart := chartFacts_of_triangle_powers (a := (25/8 : ℝ)) (by norm_num) hL hk hd
    (hA.trans_lt (by norm_num)) (by rw [firstEq]; norm_num) (by rw [secondEq]; norm_num)
    (by rw [firstEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(12483305489017/10000000000000:ℚ)) (y:=(2:ℚ)) (p:=(25/8:ℚ)) ⟨12483305489017, 10000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    (by rw [secondEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(568510896141/400000000000:ℚ)) (y:=(3:ℚ)) (p:=(25/8:ℚ)) ⟨568510896141, 400000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)) ordered
  obtain ⟨mainPos,small⟩ := ordered_chart_small_row_bank chart hk hd hA failure cut
  apply numeric310Positive0TailsG1S1Grouped4Support16Direct p hL hU X chart mainPos ?_ (RatioRanges.start_contains chart)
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

theorem solution (p K : ℝ) (hL : (25/8 : ℝ)≤p) (hU : p≤(63/20 : ℝ)) (X : Matrix3)
    (ordered : OrderedChart p ((3522239/3100000:ℚ):ℝ) ((36981639/15500000:ℚ):ℝ)
      ((877/1250:ℚ):ℝ) X ![![0,1,2],![1,0,2],![2,0,1]] (fun _ _ => true))
    (failure : tripleDeficit p K X<0) (cut : SmallRowCutAt p K)
    (hEscape : (1/4 : ℝ)*pair X 1 1≤pair X 1 0) : False :=
  HlawkaSchatten.MiddlePrimal.physical310Positive0TailsG1S1Grouped4Support16Direct p K hL hU X ordered failure cut hEscape

#print axioms solution
