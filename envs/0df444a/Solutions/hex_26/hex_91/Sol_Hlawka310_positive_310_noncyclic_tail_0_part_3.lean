-- Prove2me | solution 1 for Hlawka310.positive_310_noncyclic_tail_0_part_3
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-12-01T16:18:15.791573+00:00
-- url     : https://prove2.me/submissions/89c4d7a9-94ff-4b11-98e7-1b9349b63e6b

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

private def supportWords : Array ℕ := #[978412164446525372948246628230272932431274509336713324471870571819313580383646887017497464418916316315666152933984475122342783268714056730020327181648042628186986385887648713237448698927001586970968557370713168728629679196215866081003655637336281996703863780598931547985344265600873088978584209739773880349480506285534344941219791143270018671770169872272686814702348600224756491226339687428009357484219988262590068,
  993527930516330940135416996119870446839844302910732898330414889290547827956884736872098941729751695531711649936557967551316697269551548056201056469096155910251575844467826647919757797211984693214850277694681400960401186112527724919425630778053003031541235657882260056799171194205627752873724323625656569106746149206120819826962703584813082905952680748252674568454244826489820535484288660032593895135637939421444929,
  450094603402651287787809233774055641147969714444274658692350399725969428684656308238846216750383459476383436589304720861639246560281963083194175416311379948194965545144543616544428733331092450612544477428975028010814417831007475976490811294044387502564186557298807671249133379194191028890429810715250626040788493159724767412478979383011338974324718827973568909071557695291146157069934307641850585179818330337153357,
  957295876728924778259912389271617501665833410806583091936008741074936161148077851421379721127586615355903832022306650240224752741155665776315878514596821258622378824993673139685302263720047106841479571156810986614716189896902670426837343167079462082734439963241694388745204165602977085778018451128740349002503248128050156674134902702294562726132032546273343256772490316665678378217051855083147761867545841461013487,
  985399903535879031323760551044224720083002767708096196105001598832271784383814210793996917445312129523162963545542011673125928413112962323777532092510230945888426477790010959579916404290216853931425310321301333325440217955756144456758877881953907074729276489858540546164166905429048947275548741961426513395094309443920384756983057564163559190971758246653641484902029378677542950251293550497160565803144919503867887,
  993698106491198186497321090532846610392371409872581920369664988042089200770383546503388410684700548209181262195906828725098498646998922899728583491345343602096361443853529150668228752695395817840886438603904468579348129661186872552238970319701784611180739546185974606884614626121890713990910495825226360495510197639420892520738074153065748831063361177340678004224600549569524436957412460354044250239489505970839412,
  983721797324089465626850612930550294215964893374124681464709106048264326842306250842694350718861810310288424891020169545465985827183115095185895848575032931095367497663375887795168522216741980860041959621514382376345873456841419949616797271464644976200384854600752383670366442933956143005988869697897594198637909035925322239319540553354141936951162463729049939083670194067064093537794020422849289236830506788979226,
  463277315610921837290625871718167446271486574072407901298471641968539213445293461762834815131966810944181243476752714852962995365127708023286985281142834232687565744063183419652976629796739585685009822124129614571581687415166901190834143669895662893347438122287893109010154597328420602524643293441955537804637998932074615980214792030042327915732787167921396951874805731437864336229598646909564136119789691844517100,
  460988218733586182828238965897840121031229377550627849013941688010452758843690116126010153937563019442769940170089092304243403471173886112722380150079723877267572775900443013189968380568631365387223275378681891940045200162474254756576155394960748695027707811318204870328068318079010265791826857852211930214158321105020984131341846666930613264034970569082401082892085449567433803277135076406059907390889787142543984,
  976151605364582208210624246065835951815337465696233676415421455735627089709915475771818304425138786921931539619317201032211870175481980995933053990282627104038313593505701141170845103801510096258327838573307372635580879301972709903543475476754634323661706886852032676194469229570297557238641144144286364021826103896473926545920146214175844626357736209236312185748868899698405913484225201978576677995877789975314485,
  489100326391633400203931212446538779593089565941816353675133025059895337891488569951333296822744193107696177800258079423635783543232317840204106385182997403275319501794767800475937659661797995510946259867727316652242737593704441617444747319003922629819562441948046148303167232455366961401976941012163306612341389693913332406515689839107123596072646666577832299155885295704491829821357437980211638568085827552937327,
  490795598530140909070358727443202010065221127701133529475755625863459958640140659194358335560062696162215605527584305822442323086411029653464957064518640839386314021894437205446156168299259823407777903489847767391362047039681701093107344346195301804540751860742982234957661812151625389397961883126133506955584195552993769545661678383097086077738557914176058532264015653977574550675038108275025853938481586456541642,
  1018711568092513973830507916219113772826226871269547146824041989407468587345127444373188099576903840851458755434887903414818052337405601471769722238266044630744905203275795395425469813747458093455112719224539139903536145016608566765292068999473325168532136045819744862197197591928711120308393340207377812487813403528590588574693643833814898672470988480977084678618056231624254824662351732767372997512262132279996862,
  579404758227434786478867164209996508139398423396807131299263768232008590062164454229270195736163126432710995713648470464157579977454584777541431043701722630790620643871100138673621063189672598182319772039321814583728892764171927423932442224197156355849981507720476191823194514507990224397909854676668310080739615229573261889831962304994443644555212847574998734720270784773729811837512812372901208536226371739015338,
  909480887014364676372651007974182114143074185399627918926201892055863390249762966798730301411860901294756551331109906118967412035553464051120635886506379929561553702406166571083399447926272196102470617472277445603913466416329454561434919002648929563637517031226026515209405162925216686801304743287307966430471436162447207094684038151440108769528462865968519306139168480880382585630511130355649593048476778839660460,
  534807237209055894299184704439545407506555348340539471355617797713376566304248877123143015860580073190328688732759072330978390584857850648445512019016694503233021594223445871723692314735760269036819418420822296752544099541753602356842512603191991446426223471961331222103912472392975031864787237302509377798653835478067960561706794230481015404683284542805537078936295617671140315676063892699166222416930602890206982,
  1084702811351088020771831404453231692386251753178448849272184287572392587687332850028914951770264941034251534570355510585185613317415787389083610509904040325967560626207752900288482230110677360980570778472492054748269076516478179567795159978437534043785279922426130607221432448983436583201020534118914939503709127672371785082435014410486157336984827690948486573029339274518606410244898239807304029195505423997921026,
  981229919901348101641845231079928132171577139736787593824754903322598460715239747545994525297920023090056363334528078916209462628810797729283025576155224719262632106319506627228966629208229516560895661283084053787980118502043254230538972965489045543635702444949914419212180570848584830818294665608096803113647131947336258849016754526268081009145357225852845576943793148518062668779298868995431862722694602989468486,
  558504138961799091438277365534646093516151108668861389329508973906920139360364927707918627673631575641893628350633693227541587909816994113525519841774135207599916608847477883615233837844329386796630375063532220422492536556327795759713353701942878795385466768942957068076660218913854225604199609132457877626376419256181440527171841693961551832353017177784131755408059542527998549805680347253355523728040953522928224,
  762277404902198646859839753900442679299748190496253752929877403086291609775144133198624843769969847885535478097602171906646228074639341770357067688967779331551615379568462485200019377559242336420405378813919463525226260728515528141653721361697754575473782205913265292364825711862188964240056604209998504988430526403724720881044878036541030226012192642164954186203792932937958948975712667336326273810611515314646790,
  836872355841446899037908728636924991414779018013018048693870959517550937569077064866164494403971174646687407712275834560893967644209356450295439011599681866086796527277416155506626427191230125967682168726824642728423774311960811655613759041774030530200563074524394605884028270893834066384821106769835987593864637693936553895322029559141824395584518521044817376365383453221764545601620120233281334801795517034084816,
  1050447522523510599611401129920360141487552084645258885649718250802810989058536274399261404019426641054176878681200453356291950691208442222243739944647966338078165627016118451171727227107093823350181742628214806360636000142266335845002943216761546958247354498250922797337647632910100901046957110990630655631115713447170283415517458304055653841065105409644592880272956850923136177259759857213131928810980543904497460,
  1065823230102398315441487973901165386552078342743237737359068550900763354700203457740835028181853149505712226572221014708334951877718345171776088444213933689539311221429047932610314122728166562070137752810826864219419277173373946478792497990939967239250055779640904751472387891441947917472243575621970499973283903308298441438879485017317021736992859045818642507586341938353245459282555769715654253889483845013297545,
  844939492049670302206960233063265846353279038784986691572074906998751693427403368532796902198179723232995662223657785506985980393100039103577187858434319914516286657655006120987785778399775284066236081519304725896753264470395675369377474370495286181099831217946468819289714611360418732647082863303165949746659607974762776403822895271305248325360891519568618527549685759536335630261591216214160514908255905458522463,
  546580234193346825511409557517722107242426840678312343990624337501066958646791350817189780112635414116158187371301389838254735894640532792672508998227645304021651560953657254788724795382874102518722189670530812645695840720959764964568015245223689305150714092536423375140842467570549652471987526041007764659300258533555896549990653455006947055252744883477021347873598873287850442054206706943564549110496132180685013,
  614611684958415699252178350494671238179232371148175107472866039881443894958047918065867970112002594046505177895204463492829133087661936054284956973226703801219726156607051768629872323935136308043354025304185281212451147041580976120441452634096538285381931381846087302264869131882875274273938664438172725917634391672680858906585666738965438243127212304198294657266995439584711786544030939140031511214097185404428284,
  1122433531151293068650007896945893797896578660117206619194789613886412351796919970833037728130135106906427734532128505516091483125543250326390317962896592016641166464560653062158967891390230125963539908257309330137822111189434676787506699733632386240184873564076246688090647987390981870249219340157172898243588754084882146085161729120955379119694578136180535123259922631765722381790495107057002213315562267308723703,
  678251385570564101590052468418652442797904100049973002403807707281401887042499091103447249764544920798143052749433906233727828597501093731435150434186708759574121062102871675391021085786959228326649423466272596483172092409648137801621275292672027601581147515982363546455367774659925890399395582107511549121237060446704823734073792885403364504736282130187973929912194235142327965944199658302651613965235441885976523,
  657715944862974013025112827481141036335140764311573338565671852625407027253190071488462418153815411944980720807660631115973281891078700155413157140256088309039830904619799946612613985581121193296080514314685852049597875035216023412232594556736894356178543070252686798159595512276571332683487661947381938592298018085861411797898447706145866573451445110670390017396543951109761511015651331879338233411659172275577385,
  1103182623234906103164769404231368680791583504674295660125735822299433224123967562537256572611362141913634276958187829752067921405996372940768964073794891122281270084910412892966222168041488197392783280227122397198576342360686739949033406768422157871499491536575886499778706739878590743305292431090813613262621567270303628067751789988468239335635549186318894147850106395675227680865090500887360086019083416286938696,
  619145551137735170361521840627439047391923469871686212542458549658099245174931675947997905741253915412427395187049570405289185073925066070204624283524487379822715781142554273144488986843349630463956723621172523763795011369663866559862674229155378882583061601799321286980137596782995326319138160134674855442536738383802033648839183438321181226999973821732901024110244489060237220424220181963420074938156748455321406,
  813952216231005650261310132209973613694269679548133532580301587951709499562752931112761799917312998299348962859922903850868189599552324295117969940391126178069073442103121108523660840123459876945236277356033456897854153943005359335743172317384783454866863240122599622586495390480226884973102279584845097674416223675822897276567859370960747853668936064234076715200194243064265001421441825514357013643072826998348544,
  778663282862712896424600347431770964534523530244695218995260725837146996743311172051490280880311623806450033747089650575761595650133974567783817381353277204919138304632007285671420509541871994354166826068235337721507569414559752213384461189106918497530443741121930637011480956526533663962460827741203100876627695655371573409393446804691011281077297555425634831012279204620285368621368663155883469167941752260398619,
  812886304546386429111201888042242757667809384824816198034198709547801527484000747013154369650476581596060540359806260901834505421021989995892849040519465847887759527519415929497472727955519064632795883626910557266052472240147689737463127499047722794330888542566786380630489674395431677079205537690160611460220599999244675174810305665398232928098744890325618616140494735119165340556243264216817816218407983814515528,
  1095772149550902960058123533437893087005795641487624008774904258984742564590881463545203419865649869020020686174866037643585004998477734314775368013331298094039644148883564778287818125062837496928479196727945404981307238254507896943553700564223836847744025839219515328103193329845692266638719105429848306655968752496924072904927145338295214355227211498764699391589603370437830116651747241286739400542277835209260669,
  1201317016684531693758608338207053595917566924164390111679675247642869331580733713292399391127147040650403240766198435368002769492378107393173234985014239163712454975324197553466491020178459394096757037953192413304908280247000760762835166727749515594699642340169911068759047400308785748429859819308224051352210648269877547734569979043871667989807253084871596032036254336319689296582042525357115771559889142668451287,
  1218799622731588152387999429869922628593153309354019416587015375553773493566969907674362651617988454148865611197214603237764185144521805711703143713567681244986322461452556053237009508992154450660199745956784107840720816225745463742418179970950530027455774434137772291710111393638531111236147766924474343947091753955781453999833197861573943807958293323218467240537300388968627839153367362506935508772166976204304189,
  959628330019906880759092487784187766661464202794000734215574424573406347631857710555006772531894352657388571170694337693794372678041843036688094932689635192474860512390930573955401577143630376862867849871004069091662998365093322291779311409281246946015910655267095305650549891355608679775044903158287099696053765984838252522147556956796461174201259410088416315716768800801111721566048514766773267686951415752859511,
  1063837161795306882733768438434881176068721824196071980371884830896877679765634435854621291549256284781316537666335499289886152543028755133972595964125547285379446069856773935146429146752139864184643042448080430199803499083638020836802099154962628229260763735481466380343320705811723763720047182941571085546070121189945574505201548336528112489084534353153071713881213282514228128022301936258902347220350664663769574,
  1076759059262373173018163592290770509698064520622391986824921025693552405596633843791775959232377725580890727424770560733628305346201517901691815795403121205389619406368715599088763734469109761476573582340732037076171325280400858147879762959925844380532715571898112199534101133815967204005811374490778886041456503860891697703882671657461188362789373735566414535632438426181709906987124206760276955721684380057817488,
  27993696969893066847053086]

private def model : ClippedChartReplay 128 641 53 4 where
  core := ⟨⟨(453871553/393700000:ℚ),(4607388153/1968500000:ℚ),(877/1250:ℚ),(487955411211/2000000000000:ℚ),(847263196463/5000000000000:ℚ)⟩,![![0,1,2],![1,0,2],![2,0,1]],(fun _ _ => true),
    (fun j => decodeChartSupport supportGrid310SharedP16D5N128 (by decide) (16/11:ℚ) supportWords[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(769008007/50000000000:ℚ),(38132714297/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(4273106903/1250000000000:ℚ),(2134570427/625000000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(2485125345217/2500000000000:ℚ),(15942931509/312500000000:ℚ),(2134570427/625000000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(9970095813457/10000000000000:ℚ),(34177293447/1250000000000:ℚ),(2134570427/625000000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(9970158871411/10000000000000:ℚ),(3414576447/125000000000:ℚ),(4237611877/1250000000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(2485125345217/2500000000000:ℚ),(3414576447/125000000000:ℚ),(1694755121/62500000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(9970095813457/10000000000000:ℚ),(34177293447/1250000000000:ℚ),(38132714297/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(1259572889331/1250000000000:ℚ),(0:ℚ),(0:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(9740632669041/10000000000000:ℚ),(29781773131/250000000000:ℚ),(38132714297/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(3414576447/125000000000:ℚ),(-25603516713/1250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(2485125345217/2500000000000:ℚ),(3414576447/125000000000:ℚ),(1694755121/62500000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(3/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(1967942516937/2000000000000:ℚ),(99368907833/1250000000000:ℚ),(4237611877/1250000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(3/8:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(1226279327463/1250000000000:ℚ),(24819786263/312500000000:ℚ),(1694755121/62500000000:ℚ)⟩⟩,⟨⟨(3/8:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(9542472837753/10000000000000:ℚ),(198448823477/1250000000000:ℚ),(37329168209/2500000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(3/8:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(1967942516937/2000000000000:ℚ),(99368907833/1250000000000:ℚ),(38132714297/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(769008007/50000000000:ℚ),(38132714297/2500000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(1187859282113/1250000000000:ℚ),(535576143447/2500000000000:ℚ),(38132714297/2500000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(9740632669041/10000000000000:ℚ),(29781773131/250000000000:ℚ),(314023840731/5000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(16813406583/250000000000:ℚ),(8949109631/625000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(1187859282113/1250000000000:ℚ),(295481455537/2500000000000:ℚ),(278227402207/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(295481455537/2500000000000:ℚ),(-21889834089/250000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(9745305220587/10000000000000:ℚ),(295481455537/2500000000000:ℚ),(8949109631/625000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(16813406583/250000000000:ℚ),(314023840731/5000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(1331286496549/1250000000000:ℚ),(0:ℚ),(0:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(16813406583/250000000000:ℚ),(314023840731/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8232759207267/10000000000000:ℚ),(1051754462197/2500000000000:ℚ),(314023840731/5000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(7166280495803/10000000000000:ℚ),(1001199995243/2500000000000:ℚ),(1481611486103/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8767101563343/10000000000000:ℚ),(784583284159/2500000000000:ℚ),(314023840731/5000000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(1432814899023/2000000000000:ℚ),(263785128047/500000000000:ℚ),(269605132893/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(7166280495803/10000000000000:ℚ),(1001199995243/2500000000000:ℚ),(1481611486103/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(8232759207267/10000000000000:ℚ),(1051754462197/2500000000000:ℚ),(8949109631/625000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(4001079528149/5000000000000:ℚ),(6536494099/15625000000:ℚ),(278227402207/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(206749835497/250000000000:ℚ),(1001199995243/2500000000000:ℚ),(188949281013/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8434977075083/10000000000000:ℚ),(1001199995243/2500000000000:ℚ),(212914906823/5000000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(1478167079879/2000000000000:ℚ),(252447082833/500000000000:ℚ),(212914906823/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(984200777371/1250000000000:ℚ),(740164576321/2500000000000:ℚ),(648178300391/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(1224427764023/2000000000000:ℚ),(252447082833/500000000000:ℚ),(1481611486103/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(1651284166539/2000000000000:ℚ),(6536494099/15625000000:ℚ),(2396562581/250000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(5751629049473/10000000000000:ℚ),(723745149743/1250000000000:ℚ),(648178300391/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8900357686857/10000000000000:ℚ),(740164576321/2500000000000:ℚ),(269605132893/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(878282878959/1000000000000:ℚ),(77934087541/250000000000:ℚ),(1222161191/100000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(287617124439/400000000000:ℚ),(131233723627/250000000000:ℚ),(2396562581/250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(4267577708579/5000000000000:ℚ),(77934087541/250000000000:ℚ),(278227402207/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(4345930306757/5000000000000:ℚ),(740164576321/2500000000000:ℚ),(119525551559/1250000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(6975342633667/10000000000000:ℚ),(131233723627/250000000000:ℚ),(119525551559/1250000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(112903933503/156250000000:ℚ),(252447082833/500000000000:ℚ),(188949281013/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(984200777371/1250000000000:ℚ),(740164576321/2500000000000:ℚ),(648178300391/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(1576848426359/2500000000000:ℚ),(252447082833/500000000000:ℚ),(648178300391/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(1762598172413/2500000000000:ℚ),(1138402250129/2500000000000:ℚ),(104869027271/500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(1899800427299/2500000000000:ℚ),(1001199995243/2500000000000:ℚ),(104869027271/500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(984200777371/1250000000000:ℚ),(1138402250129/2500000000000:ℚ),(249940626583/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(3/4:ℚ),(1:ℚ)⟩,⟨(5751629049473/10000000000000:ℚ),(1138402250129/2500000000000:ℚ),(239316587437/625000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(8232759207267/10000000000000:ℚ),(1051754462197/2500000000000:ℚ),(847263196463/5000000000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3393355029/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3393355029/2500000000000:ℚ),(3393355029/2500000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(3393355029/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3393355029/2500000000000:ℚ),(3393355029/2500000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩],![⟨(3393355029/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3393355029/2500000000000:ℚ),(3393355029/2500000000000:ℚ)⟩,⟨(3393355029/2500000000000:ℚ),(3393355029/2500000000000:ℚ)⟩,⟨(3393355029/2500000000000:ℚ),(3393355029/2500000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(3393355029/2500000000000:ℚ)⟩],![⟨(3393355029/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3393355029/2500000000000:ℚ),(3393355029/2500000000000:ℚ)⟩,⟨(3393355029/2500000000000:ℚ),(3393355029/2500000000000:ℚ)⟩,⟨(3393355029/2500000000000:ℚ),(3393355029/2500000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(3393355029/2500000000000:ℚ)⟩],![⟨(3393355029/2500000000000:ℚ),(3393355029/2500000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(3393355029/2500000000000:ℚ)⟩,⟨(3393355029/2500000000000:ℚ),(3393355029/2500000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩],![⟨(3393355029/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3393355029/2500000000000:ℚ),(3393355029/2500000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩],![⟨(122591265297/10000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(122591265297/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3393355029/2500000000000:ℚ),(3393355029/2500000000000:ℚ)⟩,⟨(3393355029/2500000000000:ℚ),(3393355029/2500000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(3393355029/2500000000000:ℚ)⟩],![⟨(3393355029/2500000000000:ℚ),(3393355029/2500000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(3393355029/2500000000000:ℚ)⟩,⟨(3393355029/2500000000000:ℚ),(3393355029/2500000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩],![⟨(122591265297/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(17766802161/400000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(3393355029/2500000000000:ℚ)⟩,⟨(17766802161/400000000000:ℚ),(3393355029/2500000000000:ℚ)⟩],![⟨(122591265297/10000000000000:ℚ),(3393355029/2500000000000:ℚ)⟩,⟨(17766802161/400000000000:ℚ),(3393355029/2500000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(17766802161/400000000000:ℚ),(122591265297/10000000000000:ℚ)⟩],![⟨(17766802161/400000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(17766802161/400000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩],![⟨(122591265297/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(17766802161/400000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(17766802161/400000000000:ℚ),(122591265297/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(122591265297/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩],![⟨(122591265297/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩],![⟨(122591265297/10000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩],![⟨(122591265297/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩],![⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(553604699439/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩],![⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(553604699439/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(802323489079/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(802323489079/2000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩],![⟨(802323489079/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(802323489079/2000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩],![⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(553604699439/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩],![⟨(553604699439/5000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩],![⟨(553604699439/5000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩],![⟨(553604699439/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩],![⟨(802323489079/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(802323489079/2000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩],![⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(802323489079/2000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(802323489079/2000000000000:ℚ),(802323489079/2000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(802323489079/2000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(802323489079/2000000000000:ℚ),(802323489079/2000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(553604699439/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩],![⟨(802323489079/2000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(802323489079/2000000000000:ℚ),(802323489079/2000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(553604699439/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(802323489079/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(802323489079/2000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩],![⟨(553604699439/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(802323489079/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(802323489079/2000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩],![⟨(802323489079/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(802323489079/2000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩],![⟨(553604699439/5000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(802323489079/2000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(802323489079/2000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩],![⟨(553604699439/5000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(802323489079/2000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(802323489079/2000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩],![⟨(802323489079/2000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(802323489079/2000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩],![⟨(802323489079/2000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(802323489079/2000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩],![⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(802323489079/2000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(802323489079/2000000000000:ℚ),(802323489079/2000000000000:ℚ)⟩,⟨(802323489079/2000000000000:ℚ),(802323489079/2000000000000:ℚ)⟩,⟨(802323489079/2000000000000:ℚ),(802323489079/2000000000000:ℚ)⟩],![⟨(802323489079/2000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(802323489079/2000000000000:ℚ),(802323489079/2000000000000:ℚ)⟩,⟨(802323489079/2000000000000:ℚ),(802323489079/2000000000000:ℚ)⟩,⟨(802323489079/2000000000000:ℚ),(802323489079/2000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(802323489079/2000000000000:ℚ)⟩],![⟨(802323489079/2000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(802323489079/2000000000000:ℚ),(802323489079/2000000000000:ℚ)⟩,⟨(802323489079/2000000000000:ℚ),(802323489079/2000000000000:ℚ)⟩,⟨(802323489079/2000000000000:ℚ),(802323489079/2000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(802323489079/2000000000000:ℚ)⟩],![⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(802323489079/2000000000000:ℚ),(802323489079/2000000000000:ℚ)⟩,⟨(802323489079/2000000000000:ℚ),(802323489079/2000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(802323489079/2000000000000:ℚ)⟩],![⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(802323489079/2000000000000:ℚ),(802323489079/2000000000000:ℚ)⟩,⟨(802323489079/2000000000000:ℚ),(802323489079/2000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(802323489079/2000000000000:ℚ)⟩],![⟨(802323489079/2000000000000:ℚ),(802323489079/2000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(802323489079/2000000000000:ℚ)⟩,⟨(802323489079/2000000000000:ℚ),(802323489079/2000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(553604699439/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩]]
  bank := ![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(1/4:ℚ),(-1:ℚ),(0:ℚ),(1/4:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)]

private def tree : ClippedChartTree 641 53 4 :=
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
  (.split 1 false
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3398911585893649937141951973852646714284670711576282684045599283105968197898688912130233488892466508103154043746963937013230797869237007842346486495301613578307170891170643038394836566214285847568486295372565627463658654548499299062280481793462528 (-770619492531057707062587/196850000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3396982680390419587203178790314979795657317164012915547363905177149274949570172950512220174459708190752305072566206173651312437098133438627502207403441604427971542421435670383764942089269205655083067693690958203815835236197454743573453050214961408 (-1540364335289968188171381/393700000000000000000000:ℚ) true)))
  (.split 2 false
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 1747829789605109311921071006011259240400733886079229065545115695663542838656526468386603952422116353940354533627284242253895462793522797996063304350046217957015514997488774524727654827286665618886220878523986480771373648697547699202524730454691969 (-3540385782529474080431763/984250000000000000000000:ℚ) true))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3400164026542050352091393611130634043053944137943662248923311686294291996644355596736737779718956362498546214450021537072047369274918648126779185427796608743454627693850633493395184107728378405770328967271436185405250710351830178082066568982384900 (-154180690516604728775757/39370000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3398588890460802055313912738856880878520500651975703113432743657604376367319891851262978993822030240472556118633908635368452903414920275460924070521723846120720527110768596392136503554542275248707215862146218071412765100521839821888439939768520834 (-770546328537499391434203/196850000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3400261989050964339450992857731999454950554102587617971357865589130779644249674490823074087684929477800039477392472792246031665660910151674447447934372325566034581666208829696615657803755819895844654243277178342328098495567318760878191317808140544 (-1541851323054729780323037/393700000000000000000000:ℚ) true)))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2450730404404548775839286513375915864033352723896163536145491786153187442180874834368823805796527339926572679151952933557129678406334346194628042977610703859408817274697712276416344186491752892022428934487172749624674814311616120530928386588459137 (-6827872658330295509098467/1968500000000000000000000:ℚ) true))
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 3399781449213963553898036354500410705665465626663589017191305876439819634747707373236853742539109843419591768138974077170543077216082796237620189981010118846430207036115953407159661724135276438390340220664622413705578911634637791505722005103661318 (-192704175827749513010481/49212500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3398686149702569539229502155781954207742254156480054308424928229693153923661426124660787891065485569989905344983701628794221579214728925796703849746818297460759573035834199156972483153733771565069906781059878469478567575470674532546304719725351174 (-19264209317139160144719/4921250000000000000000:ℚ) true))))))
  (.leaf (decodeClippedLeaf 16 3397390471148080035385805806326848791381940164107508247245709632723216949006804659549137710439854169594195254506832355973052491450510101703949432486485839032795672244880035190565312252864159586877834112254429792009522750122142716062392360142196992 (-1540549241812108900742703/393700000000000000000000:ℚ) true)))
  (.split 2 true
  (.split 1 false
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 3399233291543104901405016093340200005396618055385453622925879233777278230893109656669684755348167463624112109735668869785150469924652167801111685564318928029708012201398457221433589767220727075888597202006248400136521679793255419480889226600951936 (-192673107471065439612933/49212500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3395968673351857139310910663715189909991147649109652883738322364176001193850597705664141602507461534902020952965104374664919081252599769184488952866592122532179866265364010140766368683113116336736099062968280278567604548519718428869761387689668736 (-1539904519228945641759987/393700000000000000000000:ℚ) true)))
  (.split 2 false
  (.split 1 true
  (.split 0 false
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3400141261524025446666101200124894456957842596620336639746959651504980525537830512630507802314454375755870877310620109573337566261922566173362082124350896962397721589683635224887042249917941983802680378945796035902724025540167037215671276839071872 (-770898274605329820379959/196850000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3398304484017080781288904353672912817299721506953454013138411285304414769206552617439667519587062374702801821606247729777047351290201467884155659618373974350445760080990218210762744510334152933060600576622047261979515354059973493015293894804107392 (-1540963710601368172235451/393700000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3381936383963419905078177977143564712548155602723695970011356776056148542098753183526983373601978638568598748458303234890292503413710764988009227739546891428115380833529389114063346786594620813622447208641989610167716493344294936516565943685521536 (-1533541540369369485933759/393700000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3399704584719465773920240165383336746153065092567305488714183489956755025041341489553385877001559529948458259165968917846701820005166723694863043809321679721286543730046047630983723085223214243102669663552729927482608281158617317428670486057984128 (-308319709489709220053457/78740000000000000000000:ℚ) true)))
  (.split 0 false
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 3399847504231939296836157240510872911194339295341066300064813614992738233165043718185917392095625861619163744884422564750618642155359637209134776926006923744051811460543528605104631428861527849043720196322571112609585783517887297369520846029619328 (-770831699108576840156943/196850000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3398474440244325047234574030173722329848380028243075275990476833047710221970880274883400292051334251259268988106716098608522279621145148342095299232731784297645359845497329722960734955149737840592847966167045242976343552525364490491885835422773376 (-1541040751329020477168889/393700000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3381913202194493417213227734876980458268588630434738805968698843443688866667741335325987911929385891449574263744225348531426510336903914836663159262157875982036724181299813081575908697962147810146812082032183093461307276520354347565178985980366976 (-383382759975569177487993/98425000000000000000000:ℚ) true)))))
  (.leaf (decodeClippedLeaf 16 3380599160553382333058285512026133575296985072829323554468541090953271689616457447271254530375431025016127769755291553403603999153822559230265006030521385720618681524927211854136572142375702306414394540329853159329356095744670323089549987501174912 (-5988028027540722834651/1537890625000000000000:ℚ) true))))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3400756646324772348847602948685496059955466995715706883908721504691307525374116863178564869916031659131448214183026047246411121969297668588886919761807594530961411616840335064311240765810357044189837921937222354149289017936648957279134895380713728 (-1542075599877723817170759/393700000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3400772743328364385663214897913721057612527955518474412065829273617347919086952326190807743747947520757701395290589159164287318536255174262678907803892212542092454909940336542555523367800731803574764472959961844353284786294655892398007119763820808 (-1542082984432388605436763/393700000000000000000000:ℚ) true))))
  (.split 0 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3391076981498192352075357136892412130812959175474273870904033547168559705471619044333783341244232590072678642817105911344856647921717369354581851316230808933821370573232716243679007876044839724330572880290587380598294138514896482627011958043922688 (-7688431926352697753707479/1968500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3385929847388499507928358321778900171344689702276044511200902681640275331074377675819953823799826697113275647893626876734690852108530223932367888595780895495978684790353037182319949763592158093250465189991311589786417304069383158691836417626689792 (-1535352412155225475176843/393700000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3390893324585042996611353683250115581423390655624422109113541082697858911848095129384639010034874146345177556852329071594743400474688627079312651133367203082500292928001747288132155043638623555540059531714579166066313096988718793344178751430967424 (-7688015412210961491350139/1968500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3385656484843682617414705042730243621116506499603865203619231454986392957652795421064662499245382713954662207044834304482230278341210925182791233671732002231193647432490575057214971928725772100811385647166300688094111675900861890502193263434879240 (-7676142258010577107334631/1968500000000000000000000:ℚ) true)))))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3399537623889330058368238225296776353201051077461364181097261425709169724280602798756238691943608472970460373408908760922459411755996269190665136255320325523975485833993240043480571852653365137941444950234710616739333940729789052645646087850905874 (-1541522832868020908727777/393700000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3377242258084261087603615008476268917235256494876230121757926223873609722625573664271904373961233315035982586754362854746055556121288990059853840133953557470709514802856550337260615292542857914157346493220878341018854650970494620818085843003658514 (-7657065150710879781279603/1968500000000000000000000:ℚ) true))))
  (.split 1 true
  (.split 2 true
  (.split 1 false
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3390531089910363214463283671836966917417714977207956826187508822370452567163087119420474728637181121548094599688397530874956687214301563941866712893659099807868284081003103687912208999439604286109931098043366591521484374435116943106730320026312834 (-768719408896520312376879/196850000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3390598160758662562551116030594802700561627626276346538130217504737903063307050762867624335768345292945070312010686337661235797598912597080316379894957606151874247856397579871678816246906058109301392195774833627208702403310178689871666551866540162 (-384367305239222706417201/98425000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3395570181348697924095487075636881698816783165513521127044057999877961893958632645279066433754192944681946268399637719821615079669084147155594508384628972448521115463878850712186150967884910334352742849418251545027077551037484090995602550663360642 (-769861917166334570958111/196850000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3386469487712798056923859138049093205330809080147567262060798780735719172167409386364969624938372377970284199480789731201632081932556489358615759503679024660762750782748713527434505186664047003776503519374019520207370564047447808482256175332151571 (-7677985393827249244605573/1968500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3389001535959027144391385105373676832686904268139463815344121308888143561744223365597340504325343192314353966969698190724244114845134960359405373949149729096379245760488059595634655229494127222712254893892034466761291978734768105609844765164626050 (-768372616824285953166267/196850000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3353739226305830751156539211681145643679955278194789452208252050329546505988640526105461864856950532251997583826056438971037358094273832280607225712606069795317655747198324505686055493538025955019720514421855106474479551545856663419624876881301782 (-190094438584625923755069/49212500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3352737122714908104907024210286543708163164903976685164018398472403705873548549302383920465259542347322320165067153185289187146398372024094152842773729304047841383761918650255984492290282737572942412968656387399782562159956891280935935761690407042 (-760150563034007443586901/196850000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3398636087500459904214746623690844280191033849749418811458984515698582917681360795621023263843787591466613664629068908384904002702077723430311381254937814047712891441257954471555856960393200383903820026395975769018343139010834437734903298115850520 (-308222811612396340499847/78740000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3377980662541908632250385077890692932560871196107049741905830872288989873543678563699725504818866954663633734452248064798544151480579880418464709875606114365611798072740498513214612600399695213345102568674443619011693566953592041861301414761419032 (-1531747826069221993407381/393700000000000000000000:ℚ) true)))
  (.split 2 false
  (.split 1 true
  (.split 0 true
  (.split 2 true
  (.split 1 false
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3399413041416547325425129772569626718533130636015700480221264513914871031634557066249553339833946048318850065503742267000801787232699088647310558646690942730086502531931600902660211809979800516909348512988443515568701059104193583523550938708582530 (-1541466346968165614287929/393700000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3381835373963534637616475844431139517714003212597243238391842439094332604651021817373619858133427883222154465327813362467043006291832396016211940194876647279139451072702703472426093175863505686295910509275221954300418229971418860538986396002885761 (-191686966640525456516079/49212500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3220489663153522884060712336180041756647567869809628590622128144661415999346052328736176709062383809000545102598004582690347246888182929008325515916502533522257862012478049567987375116242152510838048137847241765008844799049193842677973649058144385 (-7656124831704819294069951/1968500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3389274768269186615756530131292783812860132903910332115058855034708825911112057329900022150137254296742326406891282782789605868902617041019650307536780787041331688654002518878054655223305299708242460838765085831270430370593939158181842106337550465 (-384217282618711058949501/98425000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3365980867302793814206644988281131492792755023768097730192422695835735387784408913494640818190967159701229683541096528550944037325832443204423106739867271592798157764330799913695198404978293164178294424036139889872232493704974704847182542097158274 (-152630650889195299206471/39370000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3363967986492799609792750143121149858415981914051265002359293479212635765843269606988566212232361336286114579217105953030466126573854024916501313025343756415380028585473892257528843353313715322794858165593129858833949029511092599074681790566846744 (-1525393779530485261802871/393700000000000000000000:ℚ) true)))
  (.split 1 true
  (.split 2 true
  (.split 0 true
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 3400189239971624639076953809974709436046857195049699088783110215679321390501408279289219725443240193244486387077189079265824441245484773923667978572772608515931100331193770895950005376805136190668363119731686637773526911702815628927332612198453526 (-154181831766001014748887/39370000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3364698889434209760472165111243519149379176773529180474505424135002172010157954998447995131221213805051140134704534559087228282092888379996007736014002791472896868193385591853741684674717635982246534637643178498386680252800345912428040731786563862 (-1534451514163974947376219/393700000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3301593999000278485721933579853520806667047800800076872730509948708762007268680560203113797328429179309089353688317156197931573933055303556794771773702718819231783345367480591317882340676317339172989830792244584084739264589245718444571412835324034 (-1531739848943245204224507/393700000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3195983694282365822705908990539250267977553423988779371573231508704531693052292557123364679295808472626986534837762033230235746473922821077903407804255529646864652316689788279692194278708020174016213854138703969042708896367275187891731700151570712 (-383617417425334915734087/98425000000000000000000:ℚ) true)))
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 3207283634522273032954495882944339778326091879660320758064199288893057921085634509447329155364690543546851881341901189416155458985954019435591736225181307882557894482029673112561339633991317911122086150271857941675613030760241549183829200100479256 (-7649111698956778945827987/1968500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2601513381273456719179143534428502991408382144427307148179334645196127482056508217502032716467012565792162146690981439453117580838456200470298636038899602856160079627540464541448726320683400746341953767175395535298689869331734924357650931182555416 (-307120524673975292312319/78740000000000000000000:ℚ) true))))))
  (.split 1 false
  (.split 2 false
  (.split 0 true
  (.split 1 true
  (.split 2 true
  (.split 0 false
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 3395938719380771972306947526400290998805835506474899949852847227359294421845554089835608536677652544484515255749517950752446837679616255809543350232075291001309969670304662823456538007152265876758301163235018361482353136182266847027333122860372096 (-769945451614071799683777/196850000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3375956711786078016809251016342360632904275505491188834352066785879719185391708368469988108675419017657124994314831637419066780071378086506267076575150238772117931775083383505365329367672210649460249841721143382362766239462435778843262384842530944 (-1530830079177237732307821/393700000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3391716303428875937513374466270828986811125435849093192910413201261114253109574869221087307742874794031840829415714130464783461587256264392433523176561107132592290894699438768381695618443029409832403604404607071430200482383338353370500372265820289 (-7695325312628785205034687/1968500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3324676320743084299376174850424921559978193440024799458494556622502718916008400849959333996254493970875812992567537869118321675574387664111910069296105327902907384856981971530318130670606796689474986809777158854903529150202697138006795600370782489 (-7537884575027888191857543/1968500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3350003575407534948861722242918672443095503815574181477639309650789002816156559144009679832892764716838441992462091184640296503456274679536593188941819240877931556724570993611204593234584989652507106926592993236258455854935047859539873981830615321 (-75953081404093808249427/19685000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3373923905073579519521693190008687568755003994563506125640571394283817560807285093936263313461799837701589759495566356384427155858358640607797869822733051445847906817261239499417824298504036823880509898836892002285291444001032064888093887764713757 (-1529908289218024009004841/393700000000000000000000:ℚ) true)))
  (.split 0 true
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 3396319134813553562907231431272172191619397706560595207122128232072699105257387506723252327403085165840670631060653403425982504103895472226185117528153587873693009246124718010843439747202879503939426760875941811679278629759448964974258974626500897 (-1540063433775157827400569/393700000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3019411103670108837220320272540284742318384772316942834555117140432360098160715651389801983152935200970354940389353794711894560106612500902929541690148766786677721562290773147925627750163272547324321041037174987856904682982817429847900242852794657 (-11971412227331653369857/3075781250000000000000:ℚ) true)))
  (.split 2 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3383168221489101023789192210086192559509084087899879387346519118449081211868602674419931424341936597675572219820006732015935030076663606686281998652685090208452943063108566511758529387243447977203545974217917193499410774662277827048368264322748544 (-1534100113831433937089217/393700000000000000000000:ℚ) true))
  (.split 1 true
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 2429254449013713455126663974114041172934034388567530487389588380693557839301955893393953586441189292868656833604421591086158319867085995747775450606374055951204007461081319922930809007595929746044744172005680661770700750977021866868100953270018340 (-7684621451400991116410913/1968500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2508360750801360278207792107692759796819471049714663788761547398232505862155604794876670155952099544575259131402216658258742431787105715276399522035789350460849071491337067055565832186695905522876690064157211955750541821913288289471508719900352804 (-1925942849384603658398547/492125000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1974099690865041473811749236930072836989001482676617897291450718531721706374350588397152534862924192484408173117996155898764759775758373368113398986428963855088377590362658449634230883617954803621089518890538154225073180696228161577947050118287654 (-7517490988816843587340233/1968500000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 2680256640931550250637824696213649563029041846695800927433072517736959852746531584921804788264359021377697877870244132175939298774653124741851123616603529269568764700293795647610178944404473039375173402850491346179942366260181445911923660618813725 (-385527550854209988716643/98425000000000000000000:ℚ) true)))))
  (.split 2 true
  (.split 1 true
  (.split 0 true
  (.split 2 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3400219193942710056304431632484085920421224125270671579541661961543887753722492913567413031330299556833325162826359417662384854658878082784085314567792237902287768979632446950455514907454160436857298564060091207745270661147116500158038813289406747 (-7709159578814043501421419/1968500000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3342419073647173294999847744342460952156811360832335179871928219843749379650620972959403462201181797778116506247956487579465214999132453907837340353687830952858324130755074824317688952573123430937425399604889496890582469450498816738355875641119010 (-152869576149109054963593/39370000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3045240334796084412271870192674305631111205796903214738774754198847990298265164486426778894601773894066507665355891406152744823968506054925152696853376845018697698114523181140500396895369310438404664420581394874486057779995712415713499339636400412 (-153485434056451121893041/39370000000000000000000:ℚ) true))))
  (.split 0 true
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3273124807191372117563614839943776418251955824031858435768959852507886336990129294377076719606136624071540838560604934405418266398202516460668424490372637977485548720207384388213569661203529073917331256441860337181268970861666303272007816939393320 (-1536718484737833676885797/393700000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2897405662183764467001004164075358553279874078717410764606026114336424513325620370142393143935876027772714965903820034253253764537149419754841219523581064241484051129251888813217911435015619715129927437276039857474457382471424578503955930327634217 (-1536904288089918533837367/393700000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2970135388653724477962991825690017524439535022695518849861046587704359656195682602519319420093337468844919025434820916439696527771225073389616660532532289446000482352462412913709917896375428323596729624910939151569915629448903088374714437185655077 (-384177220190696647478463/98425000000000000000000:ℚ) true)))
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3042188962832031711450062506317836530014440097481958937658744903056825153956896113156609341618844371846986597769460409607542249057206090313738219339207424266462697917422629217262069886698678417562667044365128394314815422821308722313936116565188906 (-96318874812828932410209/24606250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2132196750252739843653163650346343583675633706759312354274724750441280263872671779405033867790083433974317610119977384933235788956470407344722327603684077598828579542343823726278065137895519333605530949047401148661877474669468975508333078497075500 (-7708890904306815351677583/1968500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2734162718939078929618450243549842541964917619190909638312975235786668263336035389236919600154923405258883351807340552705435477023967066874593638314884722021894625863450883457101824523594241965912347172811213644807244414885996148894753788718727455 (-7703311170734998487808627/1968500000000000000000000:ℚ) true)))))
  (.split 2 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3267109112107933802479592287677889540173617163597492831173077223306304681596685431328200661192179059701961335949598151851534902815137192510958470269136499185871588671191798639045681743072378322386224525192196286156526039697587584039096350873604226 (-766844581081384557914811/196850000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3087329831679814714281930825149537904361544911401179355572741138743506987471271810455116256618168108530030433619139044139639144151724719095045330304748752203724560989497907185226183222738295163655990899736522880005104756003079751867600340510101633 (-383654897037356627681133/98425000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1726024132156885204092125044990809107862218368564044869367552559222566926555290321908619469452127291583152116571906233493146881302053462675848816413438885843333028413088237692298751658059874946175785163131915973115609023320281637316324694161613092 (-1537856099711291510799519/393700000000000000000000:ℚ) true))))
  (.split 0 true
  (.split 1 true
  (.split 2 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2224252466303696090787760959024617968077811107298135637423021661809922922190402377681135107012892407253532995962748144234397472330807223896739681736442416181249488384399243376957932121019307080356434711642883532999094321962554381638234314849448238 (-7707985531732888816798893/1968500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1525776678159894132218134395095694254331256865746397062297457779095695045054966617931932474973430542722742329338670752766123522341607410608112408332869414601274277314420148380521940830574538306613042815971676780271906422908239677810017908666089775 (-7707823122629198912123277/1968500000000000000000000:ℚ) true)))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2565837159833724953703998424943653872218016642861068797765449285372564961442770355212534287816996338130639657485015132176488942561837177287210786224866267077924152373733774763622518591992156685301198162218396767995765218576781584907250581476299054 (-7686554905802656237058043/1968500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2107972609179097487658312356914223616890596164683615899612317075921496501037593288872809751445008875349006985007222937008822705811806017819538056115442333865952739794258415339540108960049740647216858061861013132334714251969052885461613303696507184 (-7702181053591402105410681/1968500000000000000000000:ℚ) true))))
  (.split 2 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2535414005373603086672814706003178940613931992094048454415632682109259504520625509408807995762427767553023086967553412406545224944147145440630773568964294735743736117721119247295673445054725493113792388473109834352535964084598856366439983070073137 (-3834984945331043690612187/984250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2090156065318413170023390371482608397269223559252814553843803943847054409716179955352255527153748206550696992022015376321656792131017537652237937710129964907973786417191858211867166519605304970345903345346823431957707575209762051412071792387903793 (-7624421649800426162152107/1968500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2340196943139866419700469734259384639118018093655299169351217688883028818691053247010538944289484634007483693627240303357971097207190502822061734059121912605163605825425052379115143678549408312079617037789519411760398840233480804983575834052350257 (-761985041481514358251533/196850000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 925396290374285739509561406998557363270698416817787984065810953950000011369869261397505772332474647708316902731969915474972303037883114578367886916210298940921726745044066487577253319238562775694488429026239140240585647997236575027638633459556659 (-307966700437735604574813/78740000000000000000000:ℚ) true)))))
  (.split 0 true
  (.split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3217765492741446660139086264019330099784584616001472953561552397790299506638774486875882076207074770164464224895705891978660802406395484167673402235834633323370762387910573069055224389286471004126735027893827342639576768212324348810817675654156577 (-1963249349821718322441/508000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3092922394363010472197840252961153457037766041256943618577584496806178944251007645618199405590191270492972953348097016143009518765282583039489975063198671972805508059423116006210290500319849327188292626641845219813056791516763886439261014457930023 (-762721605510625205568093/196850000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1511334878916325456083981079284109746491326378970514119758068862078455403022445452254403413279673238857159393939462348106380896335666224534499325054866527885188183056608315437046874263534407322169322302154130530607368975398921950451716652454727970 (-7664764975774618478546961/1968500000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 2465802851950651786765290934108865109801837640172620181773765314131549113028950698551740652839567778593152217086304107052246221603817377013839736432368946563176784096609592135839612307556585623596748288608516209671550670768777526445938713173774617 (-1906111276823275781148387/492125000000000000000000:ℚ) true)))
  (.split 2 false
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2832088267257754212498655765647370814775315882113595051698278647073430287527619031837369530234509261923070320052427786087327808074881146630436755151991735793944682567808964039198689111831592725287099027003956530290095453530973753295729938070589745 (-154121059077171496861899/39370000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2527110582260265261803169554996740954556375771036982839598849821375769092591899409898947682443677897231193904355312193053584040856327987617481311188904873610277193183378839249593696490505858244572598926976762240344829735955669024563436739965509761 (-1520652466885107405610983/393700000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1912459888227283909367489871749179813126507005302282818292492587815695914920903684992566002982610728631344549608233532693573689215939056138840362315473672771670149786445257839353665241868302060273711993843043344360879203474707695887304315332284701 (-1519820381724661651202367/393700000000000000000000:ℚ) true)))))
  (.split 0 true
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 2349633538002822817248781029026963192313801570417514318849297323916642813167403148052320818308073311554843339569490419465792966844591836776674499723255936246820824666729802692914891062700643648753127845941657589368310734943806007569199735147065625 (-7696967106233127267134817/1968500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2215396144977988192433593937778072747341122785774499642762146142854113831620968790970337579996559280340519630508444301691456976956297783214711644330003040976955967698435455041578079182063643921998173509679546232948247801709645725001908149708828802 (-380133394937443888682511/98425000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1848222008372253158432823628631862352623918556475671037632800810784992103923147071888213991681207084183261593582136766556534648933568551292562577675251788054531257728056213199617757729552742353341908389597801838102795805874098174174273095516901661 (-1530295853915743669181667/393700000000000000000000:ℚ) true)))))

private theorem cap_checked : ∀ j,ClippedCapPowers.Valid (model.capPower j) (model.caps j) (127/40:ℚ) := by
  decide +kernel

private def supportIndex {n : ℕ} (start : ℕ) (bound : start+n≤641) (j : Fin n) :
    Fin 641 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le bound⟩


private def directSupportCaps : Array ℕ := #[867287349657881844953374, 857321440151510121836217, 272231146816653063118906, 276692016621178281199736, 833615644428007032585689, 474210095280881464774325, 302325676782809382539355, 462219693798231704455660, 820291999487702253238091, 296163023551550814248681, 333975498547998693560714, 434707653909072228080817, 838166300148632141902603, 238590375146316684498436, 808265911444341670475457, 841427858250210731217579, 847862907781217121246259, 863706015337802439681578, 875495266096454037245458, 861566551299386527983725, 274619495740701743631692, 871617308634146686471253, 288347529945339138494579, 420872289530854515931005, 277225224281047401619898, 853227309972697028142711, 839794765648940056756319, 438231612434409341542024, 256919250320922915993393, 852594446224496813763962, 907412348556574719235111, 892723300011623331593301, 882923539249416995259680, 249863929065833430387467, 250192692179744353352707, 442588989149716473456449, 896293233482451042748784, 864855187703460918734140, 877205915519923280982916, 866863721044957633080343, 879029260791900196117617, 868391720356664614278870, 723873518700252895201404, 424283351483861243420200, 410462669201142926930843, 877169542008024254531284, 870656418225825792542711, 264477731912108463422465, 429430569640539357886004, 848024031429239328371366, 861796002984370206375126, 862401971343031820125391, 435791417967273256539315, 883400959195310003221419, 443508858406139747925629, 256835429342866138953589, 436506643424903386411099, 850521043556390898227243, 230697474081198767067260, 858653352497231635552447, 862122421189700575931426, 265077088661573966952065, 825712853618492358819490, 771380620021677711850854, 455584594307185638540197, 861274702237462159251676, 265323201470379508878444, 263031535803243238034740, 720614715146712020602158, 467294043203738919769469, 450078133025525144310702, 849884267649837566232962, 270709074847539382623809, 458000919860385884236562, 289238756992665158671196, 817887996004510470037706, 841946711825829646508411, 850767981701325509546789, 461660346781564486534854, 865022883733049386253177, 874746067374009268290792, 279293619475746824079658, 420279327631928000751033, 272074403413548322150230, 871422570562107990167218, 254649058061076547137082, 439948222464475533672173, 439185060497262989499696, 908483232484149735727352, 881137844007987339946572, 889988065966449179907002, 426036585378754376472067, 256020854529002131346716, 902473487179419641736482, 408484670415255331314846, 893306173886354117026335, 248985817578060753731493, 858622655929651328307677, 881347984158455922953561, 862496618829744487987673, 412543098029914037258914, 894588276423418004289856, 880068455066065604013103, 849466660557000159637386, 261048655137324840695806, 423827118958184860998955, 260468897671092151529722, 870479447409566112212620, 873247143482402088567505, 439531188860048671772506, 246965088543784402977383, 859337935606581247649856, 878788246548921276723716, 431376611390327601263797, 922332359591133894829693, 251986728273766039891282, 428083579179154968271169, 828148512526658827674823, 830782429204850005455463, 821980976083477292081210, 405434904639504701458464, 228731166634626521567668, 263448731327980647237496, 396675060740872323414250, 907717136865610451454642, 914980665928191560978625, 902495300632162131636764, 234179458283252259221467, 909862147165352115658225, 219223688474244554154538, 916638963300592070386682, 404261320479266754592992, 236454983267871295953411, 384705303621548357225849, 912263358365770984931701, 860455191949090405430499, 480757264468686011991451, 740827391114123573005776, 399398962891447574669090, 822559869588758575899774, 793675092063690761075180, 219769076268168641367133, 810136703521943120120519, 239357535394825903751656, 871096041264800550408560, 225062948762436658930610, 833747621938954805150335, 875744859064980892420274, 114327379411058638638088, 415869491240711010488799, 843149782305836402454268, 840757564609452296028385, 385256795271954440540714, 816177511857274642759621, 842749794573953782276917, 135135791152022604764417, 914011472468519658288377, 233127273746392578098680, 339243337878642663946965, 833838571903519988224519, 383648541839644176853075, 835399286607038255793439, 582116899462630053025429, 986740754529518040945426, 797494217242060517726582, 694038229347938230437718, 1103007429507738161080697, 128653778017306395880874, 1257611120359282079396999, 430397563333200934527121, 1273785332312684277801528, 458125614313282165753868, 1091179572212055655212598, 587955326719261594587544, 740918413033240221111362, 178302541973645726852127, 110429458242172473932347, 727528076636571083416348, 621820580967229609134899, 154715480317581513650525, 740895376471906990467225, 1029979901413233547343261, 1004330622489667700873304, 595142498528200859212887, 729560843347122462278745, 178871293726896542409269, 996315205696633103997682, 722174237558008326008618, 538531242263764511389391, 733509473702212191421767, 559634209234996304221710, 174803750929083110838088, 204340140341667013182130, 770029613327144537979383, 136977133696033502513167, 142796739415322425022186, 499480871569677448879059, 801827404474946289756842, 166394088270538418545522, 547361143694398426968394, 1020487646387007967053636, 786298812727061754980392, 179250927785878723717034, 739324918286597907732931, 192415094130195192697833, 939510889218936343740915, 772422772485301789235210, 980257967238574945913721, 176880899380618117783023, 861215472141545168417590, 1247161672470929537936252, 607505762352972919454580, 72104347872953112274440, 111743482862533891888724, 974984590557735119763613, 545610018420650260054187, 579543899552516094689704, 207749525660437331535932, 739817463302492697469965, 815004752454245785595487, 702460267904148679148820, 931547001583084259942, 1076986078431000734375031, 27868373952294150156680, 721634815760283940750789, 848981029181523068811569, 864954463544162443834237, 120997356627718891877824, 519227031790467287497905, 701723859294008493641000, 1387784765618412830129378, 670058638972546859760230, 752025135301604413097822, 174835239905796935817451, 537097292310279293982573, 325108140569256303501510, 747583548291982307271004, 347433709265715107940298, 718587140422632106566866, 620024360279408286247403, 154690657881826448322684, 297723553672481206529612, 319047089032783980082706, 279462238037447034279172, 663327587279046296781086, 341038077618118250328575, 463127533536658591842307, 353579985268195792754314, 158152717548046953532670, 153624148802682922513332, 188549582354875834598276, 1167807869225946733215124, 1145618579970271669882293, 266897152630358893943785, 1098687934340169695574453, 92136393200788785709912, 87452811972255064051845, 1102558367041888933345641, 1078397290408464897169363, 1143926628326107381562712, 32759549247994638561459, 1127788757109753578311180, 1079095023798642216209616, 332985765844829307575968, 1065962368980110153048540, 1082143784275299606652898, 1247965655288179132852682, 16695568517937373575127, 882834867228107921514, 220581196613434953381162, 1188959958457538514002177, 1221356911495155665995381, 93901695681183320352332, 1159419230530263889425032, 18464185777183262384228, 1050263519553369618505638, 1178543027895217712224556, 276147456269485422662558, 237519667902454576983127, 1045867866271374117499543, 1100396171096698661951823, 33930972747757923115146, 1205706827491823608640165, 1038766896196837405851143, 349149490460018146254821, 345018249100848843005138, 1237135126023382854143387, 850917842075370597297219, 1376086830739781221031700, 3492275576942331961384, 962535416379349638797868, 1241993323898833861637060, 11211823476514838036085, 745596105058151180843039, 1569269167639925361845230, 213272933894044011934803, 858651843959272875688464, 942197231465226880972452, 152426438805717840283500, 915181296241917843405332, 874045465358801494079763, 33478631486488231580469, 890121352529136807470120, 55091693873185385220961, 35435157033124908800350, 1015343260375449186848557, 863619313935297940406213, 793581164181449088071223, 31933031438065898866063, 249757747712273630917040, 23581772854827442907996, 1270759251706812766976022, 894540032022601200050579, 6617256254949587042623, 2727621112544301205451, 221878934589206014161834, 76434502009454025431765, 77903217269770643580642, 546701434618188424229152, 227007095085353657759968, 591115726184704800176764, 107274289316760166973942, 631071931384530192129070, 709330902560292042096817, 673781061902019071496090, 687177228326758545427192, 16445223073446760094258, 238482608293096514350684, 1250359515767298971406675, 476698655189929413535932, 1102698464606194188569623, 536035307665507870848714, 54252798645366824919726, 533984696568414947834350, 998394611934003031384310, 411153267359737372513380, 961461096230544182652472, 55318798445316955256542, 50409118655542714099181, 469035382002158996633331, 1068993596941273155993388, 146904455473985422582903, 1204106752522019899473110, 267347426057772580595622, 1179232506874612309158880, 1135743136884488349642973, 286752229818742498477684, 95748950344824867842230, 1269472053728008027916951, 1045060816974930644830083, 70511048321375296950128, 1094138778949758493374466, 969591295349675002291352, 1057734396334297097785447, 324533413182427660764799, 81987409003942405851428, 16709823113948127494969, 246401959211389512188862, 88814181878860274991765, 55836051382562121452000, 1151433572970878892311555, 1144310262321501399474883, 1139300169857692887287909, 780544270119187051259804, 869779158006028307482013, 20433597097116632044141, 873868280945123137408708, 1150700365307914173692802, 214139774671009396538001, 57623475870552014901661, 428782466048664155398944, 960372126302106540647445, 772264041887551465680815, 1427007589437270655322475, 1125113614711993602062887, 5827667038314053242850, 195738803618228739122, 1481273297392807127359964, 171380486614883772864, 1117467911366984798349227, 13210959062422916930732, 1395726953626210173128771, 1059966762145854111722337, 433014190491302439784271, 1056577493094783951381737, 197972289577952093955, 681154498940978555811704, 129612016970162198808814, 574502641439323180191184, 33706607282681764972830, 224725086750724684128152, 1042772218244559971184634, 903782920186070815577387, 613901129637232087905038, 659868127769704124090135, 763820069962732948457475, 181112211139395179201377, 713810975668396725537071, 244872498777912452278679, 72993128117940573497831, 836713134967097656777509, 720912600763825319623837, 916674684081727567607368, 668813033288707308898024, 454644745011030246144418, 1104191998211873804410648, 226146281692566261532, 954379258065909877628770, 167005439697654999660, 410464254273657797349768, 417841186457920955331659, 107035827873779875456, 419412096009494209829839, 1008385122224531637306066, 1106419839005544597402731, 19395860514913898690, 420175708435235231664334, 637553169998974868342364, 1018006563730255890432132, 501905358829092112428949, 478542669936920154639551, 93558402509011553032340, 878785450270195914410127, 28150896028892443802283, 481601527966113858163861, 553303395742944970313905, 250444878866335408577366, 61834325854772864249097, 1753782766511578182, 1398690108746057346010289, 115461347376122651594636, 1366435055724947561980475, 127042965776814145819615, 1345988103682621023924426, 1346648148384434674448952, 83866236034928251791973, 1356560393714763107729770, 1372146935016335635133894, 1298213552407975252359, 1174592231569771065207486, 1464260589153670973641881, 1298996137082575494320837, 1453043205548584315348880, 1420418265432992796877629, 1420548455461823501490371, 61428458247507822351042, 26238866454142317, 66935495215368505315591, 1629861370184812412036768, 19155886438743651746, 4348150783141633231, 60397168560523515903016, 58977237636795913957503, 1692006145821101340541138, 1594540090001736828886204, 1583883636447197190264028, 1055102456021732965138489, 1043672211279321476393, 975431947058963744940577, 4237247085744804886357, 1107161275503545678315364, 57515727463136596237922, 1276998848403192895184192, 38075523512587118371563, 1010782554741844942319515, 74497110354031640263332, 1619207385656329016154749, 46327581453750590758598, 57874521798256415798891, 1304265528535211758101623, 161202779798809311634, 24421998988313034579683, 1309998847510133462261952, 1355634687513607238874452, 2919386300528684093340, 1176959467660126630717611, 196170390639467249093887, 1120075131331518229999392, 63533455656355731928918, 1291777806689565050024667, 4156056355372360395867, 91274133232963806267270, 445180399433128717477, 1164848801846619092383035, 1237468052797086368115978, 175405066210094639712074, 79162820179057840196365, 84781403098062396473065, 685186936999779839683, 1274237597881664158918435, 1429681269315407890651333, 1083302916461364532555868, 1202201459146633157075348, 134408890971990325969217, 1286310545223587451495636, 1536780945864899072543, 1471674435018917923931768, 1149847095430983802485899, 380815257501905923251, 333859498941698808288624, 1045179788630672040827868, 12090623548490857731005, 311128500773278407482489, 1572379261897764981821672, 335502684451907851730699, 1071793485307035269912863, 1632091624668461867660164, 1826489585160893449057, 1272659503836191156364687, 1171929328702153641941519, 11377380931789665635684, 351017460067776775348300, 320439297079804718200624, 1700105814899089305096979, 301837683740638938170770, 323443396683416428415264, 919930648738550494814966, 2116207843826525746, 26927573581730152, 1208093914691621317152941, 244376307239641970817299, 963986066912530927869423, 1169713968451068561397403, 261818209903767661459302, 1253897342356665461094384, 228103165009208262556314, 1470171349724545999011280, 264492087500245482573221, 1246423947017171024035138, 1346570271775132770974917, 603186096269154420346, 1166257226234649509194614, 318659329138535897216581, 217656992201546247577523, 1238313464513445205138093, 79398735659939570331, 1007035164779285825366471, 1307815734171039661138677, 176100389058893666259042, 1077685383302989229229288, 1330768347711392633542795, 457269367699456202549, 1022218222159365801070790, 348293879584599113668750, 1177575686148809324253213, 1312445167940201588461247, 2484447558561649220402, 323481819735988906862871, 1288198148048063115054676, 1161001435484344530501651, 1361880799161125992261556, 314543110179835532016548, 279873211979605929876781, 345686925166262051747216, 26815396955640364, 1243020864753762659542972, 1375897913809737387320945, 114274683827023403154, 1254294415728061036065242, 1263390714197820664429996, 293684383436923968156593, 926565459546504015847702, 1700779770320265630754719, 3315524693023020897574, 1091959739525742046671777, 473445202364434006250090, 1379965904171831988063823, 1293638600663385064216165, 478814289394457054803, 1312293573414645802363280, 1500579671840106931945223, 1564621002625712434397290, 4534249199727398425675, 771883001586161106987815, 320963858508772768299165, 1685629643273665746337536, 1097111710013587991415323, 551478334096019772368291, 340119665246522529872238, 370698819537514518251343, 1634120119203317168749265, 1049016905095066221841752, 1096500481619935387812315, 1070291513464547298327900, 4308995581856486311274, 851869525365849262264140, 797223153841927406476478, 6267269496024993786618, 320684130829182605248030, 5726224983176110316493, 263336770076295602177667, 1759151338969704840731503, 286696941294266976752890, 9312245043278152658572, 1207159165794897689935163, 1506444457384616991821512, 1436276896190827740631, 340444033921285908057936, 1467418657750309433874561, 460586236977108566128765, 1221198165296472687344896, 1596879313746752063034931, 1603177417290569986176586, 44921502992296015752885, 488795650464170228744244, 1414882799895329869438665, 1273099829706806061447677, 779024020333397372904134, 91549523436963870399780, 1352150558957761028760485, 530471655175337776691023, 1629004588276080808227465, 1695695241745517932965382, 1497607187920181568572534, 1240504199038927807054408, 892659581339594078903761, 10365727234929321775900, 1069061652076540537754081, 1501163627052697789661908, 1599777524219881015223266, 595394645091542741596140, 46548746122058888113499, 504864366765795794112510, 1143344347797761022585561, 1137089339253797783863326, 1065866785118348686815666, 1035517832497729122844809, 28983048894904937017270, 59993699930942201049494, 164204058411576711769278, 37277183055331876508349, 118513258494684888507933, 328576635279432386965407, 857612496742206080961185, 28229361043711918211472, 24562890947886001678389, 901268596527527682733561, 773353776187442242519161, 2151071909594714403180, 1191467309433979075194741, 10331337273467021365857]

private def directSupportCoeff (j : Fin 641) (i : Fin 3) : ℤ :=
  let word := supportWords[j.val/16]! >>> (86*(j.val%16))
  (((word >>> (2+28*i.val)) % (2^28)):ℤ)-100000000

private def directSupportUpper (j : Fin 641) (i : Fin 3) : ℕ :=
  (directSupportCaps[j.val]! >>> (27*i.val)) % (2^27)

private abbrev directSupportValid (j : Fin 641) : Prop :=
  (∀ i : Fin 3, (directSupportCoeff j i).natAbs ≤ 100000000 ∧
    (directSupportCoeff j i).natAbs^16 ≤ (100000000:ℕ)^5 * (directSupportUpper j i)^11) ∧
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

private theorem supportThrough641 : ∀ j : Fin 1,directSupportValid (supportIndex 640 (by decide) j) := by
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
  by_cases h641 : j.val<641
  · let offset : Fin 1 := ⟨j.val-640,by omega⟩
    have atIndex : supportIndex 640 (by decide) offset=j := by
      apply Fin.ext
      change 640+(j.val-640)=j.val
      omega
    have valid := supportThrough641 offset
    rwa [atIndex] at valid
  omega

private def packedTree0 : ClippedChartTree 641 53 4 :=
  .split 2 false
  (.leaf (decodeClippedLeaf 16 3398911585893649937141951973852646714284670711576282684045599283105968197898688912130233488892466508103154043746963937013230797869237007842346486495301613578307170891170643038394836566214285847568486295372565627463658654548499299062280481793462528 (-770619492531057707062587/196850000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3396982680390419587203178790314979795657317164012915547363905177149274949570172950512220174459708190752305072566206173651312437098133438627502207403441604427971542421435670383764942089269205655083067693690958203815835236197454743573453050214961408 (-1540364335289968188171381/393700000000000000000000:ℚ) true))

private theorem packedTree0OK : packedTree0.checkList model ((((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 false false).bisect 2 true false).bisect 1 false false)=true := by
  decide +kernel

private def packedTree1 : ClippedChartTree 641 53 4 :=
  .split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 1747829789605109311921071006011259240400733886079229065545115695663542838656526468386603952422116353940354533627284242253895462793522797996063304350046217957015514997488774524727654827286665618886220878523986480771373648697547699202524730454691969 (-3540385782529474080431763/984250000000000000000000:ℚ) true))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3400164026542050352091393611130634043053944137943662248923311686294291996644355596736737779718956362498546214450021537072047369274918648126779185427796608743454627693850633493395184107728378405770328967271436185405250710351830178082066568982384900 (-154180690516604728775757/39370000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3398588890460802055313912738856880878520500651975703113432743657604376367319891851262978993822030240472556118633908635368452903414920275460924070521723846120720527110768596392136503554542275248707215862146218071412765100521839821888439939768520834 (-770546328537499391434203/196850000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3400261989050964339450992857731999454950554102587617971357865589130779644249674490823074087684929477800039477392472792246031665660910151674447447934372325566034581666208829696615657803755819895844654243277178342328098495567318760878191317808140544 (-1541851323054729780323037/393700000000000000000000:ℚ) true))

private theorem packedTree1OK : packedTree1.checkList model (((((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 false false).bisect 2 true false).bisect 1 false true).bisect 2 false false)=true := by
  decide +kernel

private def packedTree2 : ClippedChartTree 641 53 4 :=
  .split 0 false
  (.leaf (decodeClippedLeaf 16 2450730404404548775839286513375915864033352723896163536145491786153187442180874834368823805796527339926572679151952933557129678406334346194628042977610703859408817274697712276416344186491752892022428934487172749624674814311616120530928386588459137 (-6827872658330295509098467/1968500000000000000000000:ℚ) true))
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 3399781449213963553898036354500410705665465626663589017191305876439819634747707373236853742539109843419591768138974077170543077216082796237620189981010118846430207036115953407159661724135276438390340220664622413705578911634637791505722005103661318 (-192704175827749513010481/49212500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3398686149702569539229502155781954207742254156480054308424928229693153923661426124660787891065485569989905344983701628794221579214728925796703849746818297460759573035834199156972483153733771565069906781059878469478567575470674532546304719725351174 (-19264209317139160144719/4921250000000000000000:ℚ) true)))

private theorem packedTree2OK : packedTree2.checkList model (((((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 false false).bisect 2 true false).bisect 1 false true).bisect 2 false true)=true := by
  decide +kernel

private def packedTree3 : ClippedChartTree 641 53 4 :=
  .split 2 false packedTree1 packedTree2

private theorem packedTree3OK : packedTree3.checkList model ((((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 false false).bisect 2 true false).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree1OK,packedTree2OK⟩

private def packedTree4 : ClippedChartTree 641 53 4 :=
  .split 1 false packedTree0 packedTree3

private theorem packedTree4OK : packedTree4.checkList model (((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 false false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree0OK,packedTree3OK⟩

private def packedTree5 : ClippedChartTree 641 53 4 :=
  .leaf (decodeClippedLeaf 16 3397390471148080035385805806326848791381940164107508247245709632723216949006804659549137710439854169594195254506832355973052491450510101703949432486485839032795672244880035190565312252864159586877834112254429792009522750122142716062392360142196992 (-1540549241812108900742703/393700000000000000000000:ℚ) true)

private theorem packedTree5OK : packedTree5.checkList model (((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 false false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree6 : ClippedChartTree 641 53 4 :=
  .split 2 true packedTree4 packedTree5

private theorem packedTree6OK : packedTree6.checkList model ((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree4OK,packedTree5OK⟩

private def packedTree7 : ClippedChartTree 641 53 4 :=
  .split 2 true
  (.leaf (decodeClippedLeaf 16 3399233291543104901405016093340200005396618055385453622925879233777278230893109656669684755348167463624112109735668869785150469924652167801111685564318928029708012201398457221433589767220727075888597202006248400136521679793255419480889226600951936 (-192673107471065439612933/49212500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3395968673351857139310910663715189909991147649109652883738322364176001193850597705664141602507461534902020952965104374664919081252599769184488952866592122532179866265364010140766368683113116336736099062968280278567604548519718428869761387689668736 (-1539904519228945641759987/393700000000000000000000:ℚ) true))

private theorem packedTree7OK : packedTree7.checkList model ((((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 false true).bisect 2 true false).bisect 1 false false)=true := by
  decide +kernel

private def packedTree8 : ClippedChartTree 641 53 4 :=
  .split 1 true
  (.split 0 false
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3400141261524025446666101200124894456957842596620336639746959651504980525537830512630507802314454375755870877310620109573337566261922566173362082124350896962397721589683635224887042249917941983802680378945796035902724025540167037215671276839071872 (-770898274605329820379959/196850000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3398304484017080781288904353672912817299721506953454013138411285304414769206552617439667519587062374702801821606247729777047351290201467884155659618373974350445760080990218210762744510334152933060600576622047261979515354059973493015293894804107392 (-1540963710601368172235451/393700000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3381936383963419905078177977143564712548155602723695970011356776056148542098753183526983373601978638568598748458303234890292503413710764988009227739546891428115380833529389114063346786594620813622447208641989610167716493344294936516565943685521536 (-1533541540369369485933759/393700000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3399704584719465773920240165383336746153065092567305488714183489956755025041341489553385877001559529948458259165968917846701820005166723694863043809321679721286543730046047630983723085223214243102669663552729927482608281158617317428670486057984128 (-308319709489709220053457/78740000000000000000000:ℚ) true))

private theorem packedTree8OK : packedTree8.checkList model (((((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 false true).bisect 2 true false).bisect 1 false true).bisect 2 false false)=true := by
  decide +kernel

private def packedTree9 : ClippedChartTree 641 53 4 :=
  .split 0 false
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 3399847504231939296836157240510872911194339295341066300064813614992738233165043718185917392095625861619163744884422564750618642155359637209134776926006923744051811460543528605104631428861527849043720196322571112609585783517887297369520846029619328 (-770831699108576840156943/196850000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3398474440244325047234574030173722329848380028243075275990476833047710221970880274883400292051334251259268988106716098608522279621145148342095299232731784297645359845497329722960734955149737840592847966167045242976343552525364490491885835422773376 (-1541040751329020477168889/393700000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3381913202194493417213227734876980458268588630434738805968698843443688866667741335325987911929385891449574263744225348531426510336903914836663159262157875982036724181299813081575908697962147810146812082032183093461307276520354347565178985980366976 (-383382759975569177487993/98425000000000000000000:ℚ) true))

private theorem packedTree9OK : packedTree9.checkList model (((((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 false true).bisect 2 true false).bisect 1 false true).bisect 2 false true)=true := by
  decide +kernel

private def packedTree10 : ClippedChartTree 641 53 4 :=
  .split 2 false packedTree8 packedTree9

private theorem packedTree10OK : packedTree10.checkList model ((((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 false true).bisect 2 true false).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree8OK,packedTree9OK⟩

private def packedTree11 : ClippedChartTree 641 53 4 :=
  .split 1 false packedTree7 packedTree10

private theorem packedTree11OK : packedTree11.checkList model (((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 false true).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree7OK,packedTree10OK⟩

private def packedTree12 : ClippedChartTree 641 53 4 :=
  .leaf (decodeClippedLeaf 16 3380599160553382333058285512026133575296985072829323554468541090953271689616457447271254530375431025016127769755291553403603999153822559230265006030521385720618681524927211854136572142375702306414394540329853159329356095744670323089549987501174912 (-5988028027540722834651/1537890625000000000000:ℚ) true)

private theorem packedTree12OK : packedTree12.checkList model (((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 false true).bisect 2 true true)=true := by
  decide +kernel

private def packedTree13 : ClippedChartTree 641 53 4 :=
  .split 2 true packedTree11 packedTree12

private theorem packedTree13OK : packedTree13.checkList model ((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree11OK,packedTree12OK⟩

private def packedTree14 : ClippedChartTree 641 53 4 :=
  .split 0 false packedTree6 packedTree13

private theorem packedTree14OK : packedTree14.checkList model (((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree6OK,packedTree13OK⟩

private def packedTree15 : ClippedChartTree 641 53 4 :=
  .split 0 false
  (.leaf (decodeClippedLeaf 16 3400756646324772348847602948685496059955466995715706883908721504691307525374116863178564869916031659131448214183026047246411121969297668588886919761807594530961411616840335064311240765810357044189837921937222354149289017936648957279134895380713728 (-1542075599877723817170759/393700000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3400772743328364385663214897913721057612527955518474412065829273617347919086952326190807743747947520757701395290589159164287318536255174262678907803892212542092454909940336542555523367800731803574764472959961844353284786294655892398007119763820808 (-1542082984432388605436763/393700000000000000000000:ℚ) true))

private theorem packedTree15OK : packedTree15.checkList model (((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 1 false true)=true := by
  decide +kernel

private def packedTree16 : ClippedChartTree 641 53 4 :=
  .split 1 false packedTree14 packedTree15

private theorem packedTree16OK : packedTree16.checkList model ((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 0 true false).bisect 1 true false).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree14OK,packedTree15OK⟩

private def packedTree17 : ClippedChartTree 641 53 4 :=
  .split 0 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3391076981498192352075357136892412130812959175474273870904033547168559705471619044333783341244232590072678642817105911344856647921717369354581851316230808933821370573232716243679007876044839724330572880290587380598294138514896482627011958043922688 (-7688431926352697753707479/1968500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3385929847388499507928358321778900171344689702276044511200902681640275331074377675819953823799826697113275647893626876734690852108530223932367888595780895495978684790353037182319949763592158093250465189991311589786417304069383158691836417626689792 (-1535352412155225475176843/393700000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3390893324585042996611353683250115581423390655624422109113541082697858911848095129384639010034874146345177556852329071594743400474688627079312651133367203082500292928001747288132155043638623555540059531714579166066313096988718793344178751430967424 (-7688015412210961491350139/1968500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3385656484843682617414705042730243621116506499603865203619231454986392957652795421064662499245382713954662207044834304482230278341210925182791233671732002231193647432490575057214971928725772100811385647166300688094111675900861890502193263434879240 (-7676142258010577107334631/1968500000000000000000000:ℚ) true)))

private theorem packedTree17OK : packedTree17.checkList model ((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 0 true false).bisect 1 true false).bisect 2 false true)=true := by
  decide +kernel

private def packedTree18 : ClippedChartTree 641 53 4 :=
  .split 2 false packedTree16 packedTree17

private theorem packedTree18OK : packedTree18.checkList model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 0 true false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree16OK,packedTree17OK⟩

private def packedTree19 : ClippedChartTree 641 53 4 :=
  .split 2 false
  (.leaf (decodeClippedLeaf 16 3399537623889330058368238225296776353201051077461364181097261425709169724280602798756238691943608472970460373408908760922459411755996269190665136255320325523975485833993240043480571852653365137941444950234710616739333940729789052645646087850905874 (-1541522832868020908727777/393700000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3377242258084261087603615008476268917235256494876230121757926223873609722625573664271904373961233315035982586754362854746055556121288990059853840133953557470709514802856550337260615292542857914157346493220878341018854650970494620818085843003658514 (-7657065150710879781279603/1968500000000000000000000:ℚ) true))

private theorem packedTree19OK : packedTree19.checkList model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 0 true false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree20 : ClippedChartTree 641 53 4 :=
  .split 1 true packedTree18 packedTree19

private theorem packedTree20OK : packedTree20.checkList model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree18OK,packedTree19OK⟩

private def packedTree21 : ClippedChartTree 641 53 4 :=
  .split 2 true
  (.split 1 false
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3390531089910363214463283671836966917417714977207956826187508822370452567163087119420474728637181121548094599688397530874956687214301563941866712893659099807868284081003103687912208999439604286109931098043366591521484374435116943106730320026312834 (-768719408896520312376879/196850000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3390598160758662562551116030594802700561627626276346538130217504737903063307050762867624335768345292945070312010686337661235797598912597080316379894957606151874247856397579871678816246906058109301392195774833627208702403310178689871666551866540162 (-384367305239222706417201/98425000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3395570181348697924095487075636881698816783165513521127044057999877961893958632645279066433754192944681946268399637719821615079669084147155594508384628972448521115463878850712186150967884910334352742849418251545027077551037484090995602550663360642 (-769861917166334570958111/196850000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3386469487712798056923859138049093205330809080147567262060798780735719172167409386364969624938372377970284199480789731201632081932556489358615759503679024660762750782748713527434505186664047003776503519374019520207370564047447808482256175332151571 (-7677985393827249244605573/1968500000000000000000000:ℚ) true))

private theorem packedTree21OK : packedTree21.checkList model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 0 true true).bisect 1 true false)=true := by
  decide +kernel

private def packedTree22 : ClippedChartTree 641 53 4 :=
  .leaf (decodeClippedLeaf 16 3389001535959027144391385105373676832686904268139463815344121308888143561744223365597340504325343192314353966969698190724244114845134960359405373949149729096379245760488059595634655229494127222712254893892034466761291978734768105609844765164626050 (-768372616824285953166267/196850000000000000000000:ℚ) true)

private theorem packedTree22OK : packedTree22.checkList model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 0 true true).bisect 1 true true)=true := by
  decide +kernel

private def packedTree23 : ClippedChartTree 641 53 4 :=
  .split 1 true packedTree21 packedTree22

private theorem packedTree23OK : packedTree23.checkList model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 0 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree21OK,packedTree22OK⟩

private def packedTree24 : ClippedChartTree 641 53 4 :=
  .split 0 true packedTree20 packedTree23

private theorem packedTree24OK : packedTree24.checkList model (((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 0 true false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree20OK,packedTree23OK⟩

private def packedTree25 : ClippedChartTree 641 53 4 :=
  .leaf (decodeClippedLeaf 16 3353739226305830751156539211681145643679955278194789452208252050329546505988640526105461864856950532251997583826056438971037358094273832280607225712606069795317655747198324505686055493538025955019720514421855106474479551545856663419624876881301782 (-190094438584625923755069/49212500000000000000000:ℚ) true)

private theorem packedTree25OK : packedTree25.checkList model (((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 0 true false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree26 : ClippedChartTree 641 53 4 :=
  .split 1 true packedTree24 packedTree25

private theorem packedTree26OK : packedTree26.checkList model ((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree24OK,packedTree25OK⟩

private def packedTree27 : ClippedChartTree 641 53 4 :=
  .leaf (decodeClippedLeaf 16 3352737122714908104907024210286543708163164903976685164018398472403705873548549302383920465259542347322320165067153185289187146398372024094152842773729304047841383761918650255984492290282737572942412968656387399782562159956891280935935761690407042 (-760150563034007443586901/196850000000000000000000:ℚ) true)

private theorem packedTree27OK : packedTree27.checkList model ((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 0 true true)=true := by
  decide +kernel

private def packedTree28 : ClippedChartTree 641 53 4 :=
  .split 0 true packedTree26 packedTree27

private theorem packedTree28OK : packedTree28.checkList model (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree26OK,packedTree27OK⟩

private def packedTree29 : ClippedChartTree 641 53 4 :=
  .leaf (decodeClippedLeaf 16 3398636087500459904214746623690844280191033849749418811458984515698582917681360795621023263843787591466613664629068908384904002702077723430311381254937814047712891441257954471555856960393200383903820026395975769018343139010834437734903298115850520 (-308222811612396340499847/78740000000000000000000:ℚ) true)

private theorem packedTree29OK : packedTree29.checkList model (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 2 false true)=true := by
  decide +kernel

private def packedTree30 : ClippedChartTree 641 53 4 :=
  .split 2 false packedTree28 packedTree29

private theorem packedTree30OK : packedTree30.checkList model ((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree28OK,packedTree29OK⟩

private def packedTree31 : ClippedChartTree 641 53 4 :=
  .leaf (decodeClippedLeaf 16 3377980662541908632250385077890692932560871196107049741905830872288989873543678563699725504818866954663633734452248064798544151480579880418464709875606114365611798072740498513214612600399695213345102568674443619011693566953592041861301414761419032 (-1531747826069221993407381/393700000000000000000000:ℚ) true)

private theorem packedTree31OK : packedTree31.checkList model ((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree32 : ClippedChartTree 641 53 4 :=
  .split 2 true packedTree30 packedTree31

private theorem packedTree32OK : packedTree32.checkList model (((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree30OK,packedTree31OK⟩

private def packedTree33 : ClippedChartTree 641 53 4 :=
  .split 2 true
  (.split 1 false
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3399413041416547325425129772569626718533130636015700480221264513914871031634557066249553339833946048318850065503742267000801787232699088647310558646690942730086502531931600902660211809979800516909348512988443515568701059104193583523550938708582530 (-1541466346968165614287929/393700000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3381835373963534637616475844431139517714003212597243238391842439094332604651021817373619858133427883222154465327813362467043006291832396016211940194876647279139451072702703472426093175863505686295910509275221954300418229971418860538986396002885761 (-191686966640525456516079/49212500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3220489663153522884060712336180041756647567869809628590622128144661415999346052328736176709062383809000545102598004582690347246888182929008325515916502533522257862012478049567987375116242152510838048137847241765008844799049193842677973649058144385 (-7656124831704819294069951/1968500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3389274768269186615756530131292783812860132903910332115058855034708825911112057329900022150137254296742326406891282782789605868902617041019650307536780787041331688654002518878054655223305299708242460838765085831270430370593939158181842106337550465 (-384217282618711058949501/98425000000000000000000:ℚ) true))

private theorem packedTree33OK : packedTree33.checkList model ((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false true).bisect 2 false false).bisect 1 true false).bisect 0 true false)=true := by
  decide +kernel

private def packedTree34 : ClippedChartTree 641 53 4 :=
  .leaf (decodeClippedLeaf 16 3365980867302793814206644988281131492792755023768097730192422695835735387784408913494640818190967159701229683541096528550944037325832443204423106739867271592798157764330799913695198404978293164178294424036139889872232493704974704847182542097158274 (-152630650889195299206471/39370000000000000000000:ℚ) true)

private theorem packedTree34OK : packedTree34.checkList model ((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false true).bisect 2 false false).bisect 1 true false).bisect 0 true true)=true := by
  decide +kernel

private def packedTree35 : ClippedChartTree 641 53 4 :=
  .split 0 true packedTree33 packedTree34

private theorem packedTree35OK : packedTree35.checkList model (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false true).bisect 2 false false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree33OK,packedTree34OK⟩

private def packedTree36 : ClippedChartTree 641 53 4 :=
  .leaf (decodeClippedLeaf 16 3363967986492799609792750143121149858415981914051265002359293479212635765843269606988566212232361336286114579217105953030466126573854024916501313025343756415380028585473892257528843353313715322794858165593129858833949029511092599074681790566846744 (-1525393779530485261802871/393700000000000000000000:ℚ) true)

private theorem packedTree36OK : packedTree36.checkList model (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false true).bisect 2 false false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree37 : ClippedChartTree 641 53 4 :=
  .split 1 true packedTree35 packedTree36

private theorem packedTree37OK : packedTree37.checkList model ((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false true).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree35OK,packedTree36OK⟩

private def packedTree38 : ClippedChartTree 641 53 4 :=
  .split 2 true
  (.split 0 true
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 3400189239971624639076953809974709436046857195049699088783110215679321390501408279289219725443240193244486387077189079265824441245484773923667978572772608515931100331193770895950005376805136190668363119731686637773526911702815628927332612198453526 (-154181831766001014748887/39370000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3364698889434209760472165111243519149379176773529180474505424135002172010157954998447995131221213805051140134704534559087228282092888379996007736014002791472896868193385591853741684674717635982246534637643178498386680252800345912428040731786563862 (-1534451514163974947376219/393700000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3301593999000278485721933579853520806667047800800076872730509948708762007268680560203113797328429179309089353688317156197931573933055303556794771773702718819231783345367480591317882340676317339172989830792244584084739264589245718444571412835324034 (-1531739848943245204224507/393700000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3195983694282365822705908990539250267977553423988779371573231508704531693052292557123364679295808472626986534837762033230235746473922821077903407804255529646864652316689788279692194278708020174016213854138703969042708896367275187891731700151570712 (-383617417425334915734087/98425000000000000000000:ℚ) true))

private theorem packedTree38OK : packedTree38.checkList model (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false true).bisect 2 false true).bisect 1 true false)=true := by
  decide +kernel

private def packedTree39 : ClippedChartTree 641 53 4 :=
  .split 2 true
  (.leaf (decodeClippedLeaf 16 3207283634522273032954495882944339778326091879660320758064199288893057921085634509447329155364690543546851881341901189416155458985954019435591736225181307882557894482029673112561339633991317911122086150271857941675613030760241549183829200100479256 (-7649111698956778945827987/1968500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2601513381273456719179143534428502991408382144427307148179334645196127482056508217502032716467012565792162146690981439453117580838456200470298636038899602856160079627540464541448726320683400746341953767175395535298689869331734924357650931182555416 (-307120524673975292312319/78740000000000000000000:ℚ) true))

private theorem packedTree39OK : packedTree39.checkList model (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false true).bisect 2 false true).bisect 1 true true)=true := by
  decide +kernel

private def packedTree40 : ClippedChartTree 641 53 4 :=
  .split 1 true packedTree38 packedTree39

private theorem packedTree40OK : packedTree40.checkList model ((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false true).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree38OK,packedTree39OK⟩

private def packedTree41 : ClippedChartTree 641 53 4 :=
  .split 2 false packedTree37 packedTree40

private theorem packedTree41OK : packedTree41.checkList model (((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree37OK,packedTree40OK⟩

private def packedTree42 : ClippedChartTree 641 53 4 :=
  .split 1 false packedTree32 packedTree41

private theorem packedTree42OK : packedTree42.checkList model ((tailRatioRanges (1:ℚ)).bisect 0 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree32OK,packedTree41OK⟩

private def packedTree43 : ClippedChartTree 641 53 4 :=
  .split 2 true
  (.split 0 false
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 3395938719380771972306947526400290998805835506474899949852847227359294421845554089835608536677652544484515255749517950752446837679616255809543350232075291001309969670304662823456538007152265876758301163235018361482353136182266847027333122860372096 (-769945451614071799683777/196850000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3375956711786078016809251016342360632904275505491188834352066785879719185391708368469988108675419017657124994314831637419066780071378086506267076575150238772117931775083383505365329367672210649460249841721143382362766239462435778843262384842530944 (-1530830079177237732307821/393700000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3391716303428875937513374466270828986811125435849093192910413201261114253109574869221087307742874794031840829415714130464783461587256264392433523176561107132592290894699438768381695618443029409832403604404607071430200482383338353370500372265820289 (-7695325312628785205034687/1968500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3324676320743084299376174850424921559978193440024799458494556622502718916008400849959333996254493970875812992567537869118321675574387664111910069296105327902907384856981971530318130670606796689474986809777158854903529150202697138006795600370782489 (-7537884575027888191857543/1968500000000000000000000:ℚ) true))

private theorem packedTree43OK : packedTree43.checkList model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false)=true := by
  decide +kernel

private def packedTree44 : ClippedChartTree 641 53 4 :=
  .leaf (decodeClippedLeaf 16 3350003575407534948861722242918672443095503815574181477639309650789002816156559144009679832892764716838441992462091184640296503456274679536593188941819240877931556724570993611204593234584989652507106926592993236258455854935047859539873981830615321 (-75953081404093808249427/19685000000000000000000:ℚ) true)

private theorem packedTree44OK : packedTree44.checkList model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree45 : ClippedChartTree 641 53 4 :=
  .split 1 true packedTree43 packedTree44

private theorem packedTree45OK : packedTree45.checkList model (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 false false).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree43OK,packedTree44OK⟩

private def packedTree46 : ClippedChartTree 641 53 4 :=
  .leaf (decodeClippedLeaf 16 3373923905073579519521693190008687568755003994563506125640571394283817560807285093936263313461799837701589759495566356384427155858358640607797869822733051445847906817261239499417824298504036823880509898836892002285291444001032064888093887764713757 (-1529908289218024009004841/393700000000000000000000:ℚ) true)

private theorem packedTree46OK : packedTree46.checkList model (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 false false).bisect 0 true true)=true := by
  decide +kernel

private def packedTree47 : ClippedChartTree 641 53 4 :=
  .split 0 true packedTree45 packedTree46

private theorem packedTree47OK : packedTree47.checkList model ((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree45OK,packedTree46OK⟩

private def packedTree48 : ClippedChartTree 641 53 4 :=
  .split 2 true
  (.leaf (decodeClippedLeaf 16 3396319134813553562907231431272172191619397706560595207122128232072699105257387506723252327403085165840670631060653403425982504103895472226185117528153587873693009246124718010843439747202879503939426760875941811679278629759448964974258974626500897 (-1540063433775157827400569/393700000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3019411103670108837220320272540284742318384772316942834555117140432360098160715651389801983152935200970354940389353794711894560106612500902929541690148766786677721562290773147925627750163272547324321041037174987856904682982817429847900242852794657 (-11971412227331653369857/3075781250000000000000:ℚ) true))

private theorem packedTree48OK : packedTree48.checkList model (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 false true).bisect 0 true false)=true := by
  decide +kernel

private def packedTree49 : ClippedChartTree 641 53 4 :=
  .split 0 false
  (.leaf (decodeClippedLeaf 16 3383168221489101023789192210086192559509084087899879387346519118449081211868602674419931424341936597675572219820006732015935030076663606686281998652685090208452943063108566511758529387243447977203545974217917193499410774662277827048368264322748544 (-1534100113831433937089217/393700000000000000000000:ℚ) true))
  (.split 1 true
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 2429254449013713455126663974114041172934034388567530487389588380693557839301955893393953586441189292868656833604421591086158319867085995747775450606374055951204007461081319922930809007595929746044744172005680661770700750977021866868100953270018340 (-7684621451400991116410913/1968500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2508360750801360278207792107692759796819471049714663788761547398232505862155604794876670155952099544575259131402216658258742431787105715276399522035789350460849071491337067055565832186695905522876690064157211955750541821913288289471508719900352804 (-1925942849384603658398547/492125000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1974099690865041473811749236930072836989001482676617897291450718531721706374350588397152534862924192484408173117996155898764759775758373368113398986428963855088377590362658449634230883617954803621089518890538154225073180696228161577947050118287654 (-7517490988816843587340233/1968500000000000000000000:ℚ) true)))

private theorem packedTree49OK : packedTree49.checkList model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 false true).bisect 0 true true).bisect 2 true false)=true := by
  decide +kernel

private def packedTree50 : ClippedChartTree 641 53 4 :=
  .leaf (decodeClippedLeaf 16 2680256640931550250637824696213649563029041846695800927433072517736959852746531584921804788264359021377697877870244132175939298774653124741851123616603529269568764700293795647610178944404473039375173402850491346179942366260181445911923660618813725 (-385527550854209988716643/98425000000000000000000:ℚ) true)

private theorem packedTree50OK : packedTree50.checkList model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 false true).bisect 0 true true).bisect 2 true true)=true := by
  decide +kernel

private def packedTree51 : ClippedChartTree 641 53 4 :=
  .split 2 true packedTree49 packedTree50

private theorem packedTree51OK : packedTree51.checkList model (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 false true).bisect 0 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree49OK,packedTree50OK⟩

private def packedTree52 : ClippedChartTree 641 53 4 :=
  .split 0 true packedTree48 packedTree51

private theorem packedTree52OK : packedTree52.checkList model ((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree48OK,packedTree51OK⟩

private def packedTree53 : ClippedChartTree 641 53 4 :=
  .split 2 false packedTree47 packedTree52

private theorem packedTree53OK : packedTree53.checkList model (((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree47OK,packedTree52OK⟩

private def packedTree54 : ClippedChartTree 641 53 4 :=
  .split 0 false
  (.leaf (decodeClippedLeaf 16 3400219193942710056304431632484085920421224125270671579541661961543887753722492913567413031330299556833325162826359417662384854658878082784085314567792237902287768979632446950455514907454160436857298564060091207745270661147116500158038813289406747 (-7709159578814043501421419/1968500000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3342419073647173294999847744342460952156811360832335179871928219843749379650620972959403462201181797778116506247956487579465214999132453907837340353687830952858324130755074824317688952573123430937425399604889496890582469450498816738355875641119010 (-152869576149109054963593/39370000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3045240334796084412271870192674305631111205796903214738774754198847990298265164486426778894601773894066507665355891406152744823968506054925152696853376845018697698114523181140500396895369310438404664420581394874486057779995712415713499339636400412 (-153485434056451121893041/39370000000000000000000:ℚ) true)))

private theorem packedTree54OK : packedTree54.checkList model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false false)=true := by
  decide +kernel

private def packedTree55 : ClippedChartTree 641 53 4 :=
  .split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3273124807191372117563614839943776418251955824031858435768959852507886336990129294377076719606136624071540838560604934405418266398202516460668424490372637977485548720207384388213569661203529073917331256441860337181268970861666303272007816939393320 (-1536718484737833676885797/393700000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2897405662183764467001004164075358553279874078717410764606026114336424513325620370142393143935876027772714965903820034253253764537149419754841219523581064241484051129251888813217911435015619715129927437276039857474457382471424578503955930327634217 (-1536904288089918533837367/393700000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2970135388653724477962991825690017524439535022695518849861046587704359656195682602519319420093337468844919025434820916439696527771225073389616660532532289446000482352462412913709917896375428323596729624910939151569915629448903088374714437185655077 (-384177220190696647478463/98425000000000000000000:ℚ) true))

private theorem packedTree55OK : packedTree55.checkList model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false true).bisect 0 true false)=true := by
  decide +kernel

private def packedTree56 : ClippedChartTree 641 53 4 :=
  .split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3042188962832031711450062506317836530014440097481958937658744903056825153956896113156609341618844371846986597769460409607542249057206090313738219339207424266462697917422629217262069886698678417562667044365128394314815422821308722313936116565188906 (-96318874812828932410209/24606250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2132196750252739843653163650346343583675633706759312354274724750441280263872671779405033867790083433974317610119977384933235788956470407344722327603684077598828579542343823726278065137895519333605530949047401148661877474669468975508333078497075500 (-7708890904306815351677583/1968500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2734162718939078929618450243549842541964917619190909638312975235786668263336035389236919600154923405258883351807340552705435477023967066874593638314884722021894625863450883457101824523594241965912347172811213644807244414885996148894753788718727455 (-7703311170734998487808627/1968500000000000000000000:ℚ) true))

private theorem packedTree56OK : packedTree56.checkList model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false true).bisect 0 true true)=true := by
  decide +kernel

private def packedTree57 : ClippedChartTree 641 53 4 :=
  .split 0 true packedTree55 packedTree56

private theorem packedTree57OK : packedTree57.checkList model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree55OK,packedTree56OK⟩

private def packedTree58 : ClippedChartTree 641 53 4 :=
  .split 2 false packedTree54 packedTree57

private theorem packedTree58OK : packedTree58.checkList model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 1 true false).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree54OK,packedTree57OK⟩

private def packedTree59 : ClippedChartTree 641 53 4 :=
  .split 0 false
  (.leaf (decodeClippedLeaf 16 3267109112107933802479592287677889540173617163597492831173077223306304681596685431328200661192179059701961335949598151851534902815137192510958470269136499185871588671191798639045681743072378322386224525192196286156526039697587584039096350873604226 (-766844581081384557914811/196850000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3087329831679814714281930825149537904361544911401179355572741138743506987471271810455116256618168108530030433619139044139639144151724719095045330304748752203724560989497907185226183222738295163655990899736522880005104756003079751867600340510101633 (-383654897037356627681133/98425000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1726024132156885204092125044990809107862218368564044869367552559222566926555290321908619469452127291583152116571906233493146881302053462675848816413438885843333028413088237692298751658059874946175785163131915973115609023320281637316324694161613092 (-1537856099711291510799519/393700000000000000000000:ℚ) true)))

private theorem packedTree59OK : packedTree59.checkList model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 1 true false).bisect 0 true true).bisect 2 false false)=true := by
  decide +kernel

private def packedTree60 : ClippedChartTree 641 53 4 :=
  .split 2 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2224252466303696090787760959024617968077811107298135637423021661809922922190402377681135107012892407253532995962748144234397472330807223896739681736442416181249488384399243376957932121019307080356434711642883532999094321962554381638234314849448238 (-7707985531732888816798893/1968500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1525776678159894132218134395095694254331256865746397062297457779095695045054966617931932474973430542722742329338670752766123522341607410608112408332869414601274277314420148380521940830574538306613042815971676780271906422908239677810017908666089775 (-7707823122629198912123277/1968500000000000000000000:ℚ) true)))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2565837159833724953703998424943653872218016642861068797765449285372564961442770355212534287816996338130639657485015132176488942561837177287210786224866267077924152373733774763622518591992156685301198162218396767995765218576781584907250581476299054 (-7686554905802656237058043/1968500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2107972609179097487658312356914223616890596164683615899612317075921496501037593288872809751445008875349006985007222937008822705811806017819538056115442333865952739794258415339540108960049740647216858061861013132334714251969052885461613303696507184 (-7702181053591402105410681/1968500000000000000000000:ℚ) true)))

private theorem packedTree60OK : packedTree60.checkList model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 1 true false).bisect 0 true true).bisect 2 false true).bisect 0 true false).bisect 1 true false)=true := by
  decide +kernel

private def packedTree61 : ClippedChartTree 641 53 4 :=
  .split 2 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2535414005373603086672814706003178940613931992094048454415632682109259504520625509408807995762427767553023086967553412406545224944147145440630773568964294735743736117721119247295673445054725493113792388473109834352535964084598856366439983070073137 (-3834984945331043690612187/984250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2090156065318413170023390371482608397269223559252814553843803943847054409716179955352255527153748206550696992022015376321656792131017537652237937710129964907973786417191858211867166519605304970345903345346823431957707575209762051412071792387903793 (-7624421649800426162152107/1968500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2340196943139866419700469734259384639118018093655299169351217688883028818691053247010538944289484634007483693627240303357971097207190502822061734059121912605163605825425052379115143678549408312079617037789519411760398840233480804983575834052350257 (-761985041481514358251533/196850000000000000000000:ℚ) true))

private theorem packedTree61OK : packedTree61.checkList model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 1 true false).bisect 0 true true).bisect 2 false true).bisect 0 true false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree62 : ClippedChartTree 641 53 4 :=
  .split 1 true packedTree60 packedTree61

private theorem packedTree62OK : packedTree62.checkList model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 1 true false).bisect 0 true true).bisect 2 false true).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree60OK,packedTree61OK⟩

private def packedTree63 : ClippedChartTree 641 53 4 :=
  .leaf (decodeClippedLeaf 16 925396290374285739509561406998557363270698416817787984065810953950000011369869261397505772332474647708316902731969915474972303037883114578367886916210298940921726745044066487577253319238562775694488429026239140240585647997236575027638633459556659 (-307966700437735604574813/78740000000000000000000:ℚ) true)

private theorem packedTree63OK : packedTree63.checkList model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 1 true false).bisect 0 true true).bisect 2 false true).bisect 0 true true)=true := by
  decide +kernel

private def packedTree64 : ClippedChartTree 641 53 4 :=
  .split 0 true packedTree62 packedTree63

private theorem packedTree64OK : packedTree64.checkList model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 1 true false).bisect 0 true true).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree62OK,packedTree63OK⟩

private def packedTree65 : ClippedChartTree 641 53 4 :=
  .split 2 false packedTree59 packedTree64

private theorem packedTree65OK : packedTree65.checkList model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 1 true false).bisect 0 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree59OK,packedTree64OK⟩

private def packedTree66 : ClippedChartTree 641 53 4 :=
  .split 0 true packedTree58 packedTree65

private theorem packedTree66OK : packedTree66.checkList model (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree58OK,packedTree65OK⟩

private def packedTree67 : ClippedChartTree 641 53 4 :=
  .split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3217765492741446660139086264019330099784584616001472953561552397790299506638774486875882076207074770164464224895705891978660802406395484167673402235834633323370762387910573069055224389286471004126735027893827342639576768212324348810817675654156577 (-1963249349821718322441/508000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3092922394363010472197840252961153457037766041256943618577584496806178944251007645618199405590191270492972953348097016143009518765282583039489975063198671972805508059423116006210290500319849327188292626641845219813056791516763886439261014457930023 (-762721605510625205568093/196850000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1511334878916325456083981079284109746491326378970514119758068862078455403022445452254403413279673238857159393939462348106380896335666224534499325054866527885188183056608315437046874263534407322169322302154130530607368975398921950451716652454727970 (-7664764975774618478546961/1968500000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 2465802851950651786765290934108865109801837640172620181773765314131549113028950698551740652839567778593152217086304107052246221603817377013839736432368946563176784096609592135839612307556585623596748288608516209671550670768777526445938713173774617 (-1906111276823275781148387/492125000000000000000000:ℚ) true))

private theorem packedTree67OK : packedTree67.checkList model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 1 true true).bisect 0 true false)=true := by
  decide +kernel

private def packedTree68 : ClippedChartTree 641 53 4 :=
  .split 2 false
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2832088267257754212498655765647370814775315882113595051698278647073430287527619031837369530234509261923070320052427786087327808074881146630436755151991735793944682567808964039198689111831592725287099027003956530290095453530973753295729938070589745 (-154121059077171496861899/39370000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2527110582260265261803169554996740954556375771036982839598849821375769092591899409898947682443677897231193904355312193053584040856327987617481311188904873610277193183378839249593696490505858244572598926976762240344829735955669024563436739965509761 (-1520652466885107405610983/393700000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1912459888227283909367489871749179813126507005302282818292492587815695914920903684992566002982610728631344549608233532693573689215939056138840362315473672771670149786445257839353665241868302060273711993843043344360879203474707695887304315332284701 (-1519820381724661651202367/393700000000000000000000:ℚ) true))

private theorem packedTree68OK : packedTree68.checkList model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 1 true true).bisect 0 true true)=true := by
  decide +kernel

private def packedTree69 : ClippedChartTree 641 53 4 :=
  .split 0 true packedTree67 packedTree68

private theorem packedTree69OK : packedTree69.checkList model (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 1 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree67OK,packedTree68OK⟩

private def packedTree70 : ClippedChartTree 641 53 4 :=
  .split 1 true packedTree66 packedTree69

private theorem packedTree70OK : packedTree70.checkList model ((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree66OK,packedTree69OK⟩

private def packedTree71 : ClippedChartTree 641 53 4 :=
  .split 0 true
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 2349633538002822817248781029026963192313801570417514318849297323916642813167403148052320818308073311554843339569490419465792966844591836776674499723255936246820824666729802692914891062700643648753127845941657589368310734943806007569199735147065625 (-7696967106233127267134817/1968500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2215396144977988192433593937778072747341122785774499642762146142854113831620968790970337579996559280340519630508444301691456976956297783214711644330003040976955967698435455041578079182063643921998173509679546232948247801709645725001908149708828802 (-380133394937443888682511/98425000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1848222008372253158432823628631862352623918556475671037632800810784992103923147071888213991681207084183261593582136766556534648933568551292562577675251788054531257728056213199617757729552742353341908389597801838102795805874098174174273095516901661 (-1530295853915743669181667/393700000000000000000000:ℚ) true))

private theorem packedTree71OK : packedTree71.checkList model ((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 2 true true)=true := by
  decide +kernel

private def packedTree72 : ClippedChartTree 641 53 4 :=
  .split 2 true packedTree70 packedTree71

private theorem packedTree72OK : packedTree72.checkList model (((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree70OK,packedTree71OK⟩

private def packedTree73 : ClippedChartTree 641 53 4 :=
  .split 1 false packedTree53 packedTree72

private theorem packedTree73OK : packedTree73.checkList model ((tailRatioRanges (1:ℚ)).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree53OK,packedTree72OK⟩

private def packedTree74 : ClippedChartTree 641 53 4 :=
  .split 0 false packedTree42 packedTree73

private theorem packedTree74OK : packedTree74.checkList model (tailRatioRanges (1:ℚ))=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree42OK,packedTree73OK⟩

private theorem tree_checked : tree.check model (tailRatioRanges (1:ℚ))=true := by
  rw [show tree=packedTree74 from rfl]
  apply ClippedChartTree.check_of_checkList
  exact packedTree74OK

private theorem numeric310Positive0TailsG0S3Grouped4Support16Direct (p : ℝ) (hL : (127/40 : ℝ)≤p) (hU : p≤(16/5 : ℝ)) (X : Matrix3)
    (chart : ChartFacts model.core.parameters p X model.core.orders model.core.signs)
    (mainPos : ∀ i,0<signedPair X model.core.signs i (model.core.orders i 0))
    (bank : ∀ j,(model.bank j).eval (chartPoint p X)≤(model.bank j).bound)
    (ranges : (tailRatioRanges (1:ℚ)).Contains X model.core.orders model.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(127/40 : ℝ) by norm_num).trans_le hL
  have hCore : ClippedRowsHold model p (127/40:ℚ) X := by
    refine ⟨chart, by norm_num, by simpa using hL, cap_checked, mainPos, bank, ?_, ?_⟩
    · simp only [model,asRow,Row.eval]
      simp
    · intro j
      apply lpSupportRow_of_norm_support
      intro x
      have h := support_checked j
      have power (i : Fin 3) :
          (directSupportCoeff j i).natAbs^16 * (100000000:ℕ)^11 ≤
            (directSupportUpper j i)^11 * (100000000:ℕ)^16 := by
        have H := Nat.mul_le_mul_right ((100000000:ℕ)^11) (h.1 i).2
        convert H using 1
        rw [show (16:ℕ)=5+11 from rfl, pow_add]
        ac_rfl
      have bound := integer_support_interval (b := (16/5:ℝ)) (m := 16) (n := 11) (D := 100000000)
        (by norm_num) (by norm_num) pPositive (by norm_num) hU (by norm_num)
        (directSupportCoeff j) (directSupportUpper j) (fun i => (h.1 i).1) power h.2 x
      change (∑ i : Fin 3, (((directSupportCoeff j i : ℚ)/100000000 : ℚ) : ℝ)*x i) ≤ lpNorm p x
      norm_num only [Nat.cast_ofNat] at bound
      simpa only [Rat.cast_div, Rat.cast_intCast, Rat.cast_ofNat] using bound
  exact tree.sound_of_rows hCore ranges tree_checked




private theorem physical310Positive0TailsG0S3Grouped4Support16Direct (p K : ℝ) (hL : (127/40 : ℝ)≤p) (hU : p≤(16/5 : ℝ)) (X : Matrix3)
    (ordered : OrderedChart p (model.core.parameters.k:ℝ) (model.core.parameters.A:ℝ)
      (model.core.parameters.d:ℝ) X model.core.orders model.core.signs)
    (failure : tripleDeficit p K X<0) (cut : SmallRowCutAt p K)
    (hEscape : (1/4 : ℝ)*pair X 0 0≤pair X 0 1) : False := by
  have hA : (model.core.parameters.A:ℝ)≤3*(401523/500000) := by
    change (((4607388153/1968500000:ℚ):ℚ):ℝ)≤3*(401523/500000)
    norm_num
  have hk : (1:ℝ)<model.core.parameters.k := by
    change (1:ℝ)<(((453871553/393700000:ℚ):ℚ):ℝ)
    norm_num
  have hd : (0:ℝ)<model.core.parameters.d := by
    change (0:ℝ)<(((877/1250:ℚ):ℚ):ℝ)
    norm_num
  have firstEq : (1:ℝ)+(model.core.parameters.firstTail:ℝ)=(2487955411211/2000000000000 : ℝ) := by
    change (1:ℝ)+(((487955411211/2000000000000:ℚ):ℚ):ℝ)=(2487955411211/2000000000000 : ℝ)
    norm_num
  have secondEq : (1:ℝ)+(model.core.parameters.firstTail:ℝ)+(model.core.parameters.secondTail:ℝ)=(14134303448981/10000000000000 : ℝ) := by
    change (1:ℝ)+(((487955411211/2000000000000:ℚ):ℚ):ℝ)+(((847263196463/5000000000000:ℚ):ℚ):ℝ)=(14134303448981/10000000000000 : ℝ)
    norm_num
  have chart := chartFacts_of_triangle_powers (a := (127/40 : ℝ)) (by norm_num) hL hk hd
    (hA.trans_lt (by norm_num)) (by rw [firstEq]; norm_num) (by rw [secondEq]; norm_num)
    (by rw [firstEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(2487955411211/2000000000000:ℚ)) (y:=(2:ℚ)) (p:=(127/40:ℚ)) ⟨2487955411211, 2000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    (by rw [secondEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(14134303448981/10000000000000:ℚ)) (y:=(3:ℚ)) (p:=(127/40:ℚ)) ⟨14134303448981, 10000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)) ordered
  obtain ⟨mainPos,small⟩ := ordered_chart_small_row_bank chart hk hd hA failure cut
  apply numeric310Positive0TailsG0S3Grouped4Support16Direct p hL hU X chart mainPos ?_ (RatioRanges.start_contains chart)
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

theorem solution (p K : ℝ) (hL : (127/40 : ℝ)≤p) (hU : p≤(16/5 : ℝ)) (X : Matrix3)
    (ordered : OrderedChart p ((453871553/393700000:ℚ):ℝ) ((4607388153/1968500000:ℚ):ℝ)
      ((877/1250:ℚ):ℝ) X ![![0,1,2],![1,0,2],![2,0,1]] (fun _ _ => true))
    (failure : tripleDeficit p K X<0) (cut : SmallRowCutAt p K)
    (hEscape : (1/4 : ℝ)*pair X 0 0≤pair X 0 1) : False :=
  HlawkaSchatten.MiddlePrimal.physical310Positive0TailsG0S3Grouped4Support16Direct p K hL hU X ordered failure cut hEscape

#print axioms solution
