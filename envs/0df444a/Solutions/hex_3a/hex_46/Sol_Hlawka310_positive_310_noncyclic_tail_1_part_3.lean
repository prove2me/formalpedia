-- Prove2me | solution 1 for Hlawka310.positive_310_noncyclic_tail_1_part_3
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-12-01T16:42:44.41015+00:00
-- url     : https://prove2.me/submissions/cdaf32dc-d6d5-45ad-8d87-def94b93021f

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

private def supportWords : Array ℕ := #[441919041851487941395354790201157357760917700588231157501257414256283949826903648760610582933162429180693349792645007520546455897640363647967242348588726100008057285704936604666342994332838198249283462088773719973239329690399332497180147784145567936083512248717292833829850693249393636504104468711497031647629667670202560377197492508012973167013871155087697548188133140811309671792775640991130080128292989026897436,
  982736971046879562199887627135181080870797583384411839890130063956387009440642630752440157788006815330387739176988583858428386766381286872822846928168621940138545685822505385069219753043431109994298077908875883478452720407458970482881009845978496583846681825396854936348142547384515892977088843353365436813269830984943401327609820606419529083727156411792031155484842182189207352484869767143331039284441960629902266,
  973199960966267785788762466256320838233230254770600476947953393800099455468766268312757507300968539796857954816112671557122294036465908340596502339426276063517400749518756394115989579918380198389155976027755096207742502843619351462666147452604589345450161473433387146428958525934645968929622568752958838912857057004723916570325612218197948102683924431198846605672996074705345712713313865081653491383575919095747134,
  443278108893712406350696893811992521001416106008653991023514166024519536595425980706761080697468738820675082819852084640900270231527342006210761361475313088783479308667324156786948168865065211560737751734734040672612901234458972021062569042090094604564809429800407430079245198323183380787811178955427615565547548222575076313174901084816828724605775740686794497169532157423250134889639400789620483492775046222856457,
  990983451602442260801935076775742434432055258417554271143718416281360578732901968089188105572105181115694491077077363676379630551879813087071470308345040518731889749531070681643334509336942460816878884128191866116038520176668827120997243588884721255833049392118061880863918767429553381318967969573440976076569173737296984204891325982800502790446244290238371059819937950963527928610874732249980067029309489486043688,
  985329037059923204579913934471634123854511637426979706428158959267982917067677322077937603970409779498184174015435103782762381771392162006458647209161398912334786631635157264113554677915263927977569121512741827015887311260569027985969749510031304881439321777879941599653875654756786631037491306835153976780866982895656300401479476171086049086348878689206896020609413286778392054504277114949824923468695610445044498,
  839763627245190388270091547520635882870007995887836401742516879615272925894834498083812083687861105548433277248939954216404028089184184677268551414824555702646353437344900652361211876017020665295606958398960102429070701325589358385393090077340732282437990074550746334781645056988340699815091423793556848049449002288966035542898407682145255206049022183468462807303527034438624546753330498786677905822811215931193145,
  968174088031427047558233624383036760501136675209365218951343734947227386643675977334116266429772699580123401951009940080087617686593852070498747872227836372647083199241057931297327477861247768739143871158433091749716945841445763187236691446521524346989313319321487367733686068503286880934182954389325263689618502823525874741012645354494561031901196290183325726811634799557289184742542020006966289796431728140898852,
  823186580334791611150960029967352082360057591877555524613960251927821709916116943047660701722946036791443285490051537206665533121382956959349692564649458054115258260249343976041402207890870951479759130928834277581653467390656933111202503563343903427934265037875941633344216060792397299762833911828911402190100371878982638426719064212143930010303345900310282985451175921890911628140349514245293456626617090597129405,
  816134294965913745400531581416793639187450881149567002291310469697039904416711351269908340542848630462306185977219578759032445119600378271538076397265821468299903891327592129654820135015733548710893092516548008735004852065150977856036584337569378079474423716465604089545265070865138643225345782765783002730519123723577468445691814606760199655235512007897145850513367148396668181400777669148827483994920465905463652,
  1044824322937418554842794037975517050214807365165861637870656399755999111844037979855770073360446361445329948176531183370187524665693146638204544900947704117314509380263762896617817697393126486432915645192539802855242415270160509005137141160863117054595181630360255972679842166322791284653441980565048335074860038219663721193665148382780758183221890876833623084405698495120805234923680778066897092937901584517266249,
  510702457849162355105130962324250353374958299629274833412723741671003759764270939257473533168850546593070580876252902730415908479819287783849218913461176655700557811796714390301196513438092550013149893348344166475641058318367048229875324807817294974712637482134461467986168958291755695265335713451089390920582403113013903171588958906204204810269711175697522271396913515375016206415901442129045282036203209975031139,
  1018286788678218095137901084536309458907628007802896610597552287115742527818762212328376493214438728229040252753243664163548491265037854723132487628573529395566864875908903333907903796737533193100714244439369148844763303060602557516805422881391418399228057126951146638693151971408645841614034741012101194235255387239769020466389621278764157035373716440154890680269002213730383917936983737517690839314080385803274664,
  779473890256233422034746812127926792606311292953623429263207005104506952279748862734301286807570225300864720809503517768952672471986536512335995291553645065019907292996407201052721765682536805901695971706584142225892766504999940519767866499121746369896986039219969533948876626281618997321723652034824398287911211145842559355445458997168387918935674031279825188507652571576551664282543655380035184647330861975354516,
  770298094250709019651737321933886441971708301535277535653070412024671281887102193400968969562384939956798011789362220901945963438046603574530677218657177065532878008373971065438719474370975395746161840905594576617516401418749771769273188061993674918920129272707993371148624715287525035689918979740092054079842991820207519929326504566479474966161155829538817209602978925134605979547832792774665408484712049521686896,
  1058843675498531394662236826177046540032018391123606323311689453151828541079365563937508048139081366135372550909260707785657875808541468844803882789371280276770729292655164632488242735124667531806920338219602439949297818299587105356962480124242071317517426311912723969730641411395658383783154252119727916117270588413462227149297694834162868135804132237024176118373298747365668417447632394012336748327485758685550949,
  494861544244132201919956886043039501385789932747851296475704095544811377497923954519730721555589247568406625840924126083059611730909239266088517003707720744924911591505049378794210962779877919735537364056782317469252250848523139112371701313607790610126395098301995607250531441428294588006024214057013215931086114153862131034093891042601339600725774766118741528414287002363457933383488125567693264547262335240743775,
  743638082091878896454647686026906102801608645215166421723852280790589590221832469033613918520059315415275775581705812614401751324773407790911281128025291433440616657123737532750984497549396314746700659928334981211963694030325464248597226218169846037001809437439197403490791323890483260573161098426396662800206816071615745621736871283840207901148327228638901980067001499196453089946238411576297334191926230437403983,
  1031241586056236185150033636910912456932912726658156018607778610723959084774315289115629688107263514254849247149830768687877660044271671305345536652887325294770371403864026180240046785250958043362924794664189991399161176208039806368145590512242811835642114128703389966632028008234543881028146578192945941467062341283516794328007049057349536076154545337842619245906538541398651817847607152140801764939284101691808658,
  921761556047344308057408055173448391605964463616733369621829376022171959776404185168104488923467187496502989554900930267315696997939453041158961669282343692601536371833487169534758880952080837772243638904371216639152509622118387692781449988873911252813081033264488359149966869330613371356859605495642476099850320372523246911680580601541467547570425005604738141301280110282399484280063492612899237418103401669660226,
  1059951732945896470910621261310590861163890633695597077707489197627513282602299352797849783935653593730503323673851943436831592076865804269144581943040617790901080021504942385275127355495818409258418960909585024520957031300191963709027837837453584338447017435025232080518876680215166965129091408480071722929700579561452986050178726099271504925949936728634875548480824638246177976347001563274397899615644383373592171,
  785013116013468494342824328341573568401638784265967976807784998921772426303531073434161380863445181127519755898573222739521571609516193204819395899767885862703661213349363066095347964512715374117463293461147065402833260720852450192348697766967437785963474190225000315601598877562379322197679031647503309600030414391391560982771374017252349254366189259506095632121590041819446873199521198608113525017847546657008757,
  1001484345872897851154817641150823561747624585601112577471257140506465928231907018601978591936240469430645614769969626790303430501261757053496097537530008281032707418648912451343729028038930422174807375311097244772687817816403007431639997675974604862675576522484454102886752461740843045082827171113348884183985569712177351973170264288032822593934083273261314127994590596321999319393097313843335422203322796132595012,
  538073684082292281095129071950427746503215898700128718307659214881159910717182867707698479722719186454700425828990665499064023282447842372205766163232555019579206416239271267512923698415427558508581934928020319222360000686982495031417271276627248209774857812660207966849677352900322722838302301159059419868329945088129604063060193070261560027084097625005469902106797697277007338392745036506820098657477814752876476,
  840165914588426213341356355292613296796707575792305111445114370137233888463458563163683682832257512282081669887352654518623724016638400206000291868639357086864385727893943056229826825622100096122906748971976970718563204426100097507254858690983727305609767367287181850394053369286973820827734849900575935940417710344755640979888723209273829020308644746808358892000226089731841209070286500923764320068345184963371743,
  614260390171008974788122746816454702546527858554045606030552017130179897896400318277830262088133964513797708739240034816308072762788902018865061894237511113127508077304633200775678157876192279059916020858181280752943527878295160904364074608012241390200537534636926247473817077296061436540744062207455408760164085373169764902218388917032900835281463513411570601449789438544776715105513422727655634288907916162539635,
  616258906019524789675740368174866167721863233654851328085755959402230942850734757758342365028826278727199409549150807305016598521394161730392130312489943841175238767873779946854470459672855107418971023421426051194767601435208064304176762983495887016609338068397719503821239298644354263651676116028596788543725220914172195419761272549886811935756921195687199165570085260617023780806729126079382230369491626253538777,
  562444567984878064120480290907066262906225254014848030271156155134544825874915765014944260780106804831428705368458183587303981417652312789622483903634895155994439296504038664744093792862401277945433304757339893845089452611730880501356886559727341665259663277410533965449632651078508021496965783929939335347152359087520715945123761278734346158639052622826001731256873850907647631303607431038761764621566277907166171,
  1068912404147491018930428969595107986727203009956849486733438253585608539627731915896246887082907655032702894727374945378527683507066404004175365647972895907080392539198527587032536732885970548455946695257047406129936102524671855828594290160867035458317558933049922413144046924455377764025632146403166727733601930214722991589147524590555043284356987679624666819376920286647776174593458711944643864311931910324503544,
  768677309239214760057369170514010001419238855027165169747670499999170633933876886197701045618236670239528445903937745317955112043888125305100096836511015847626411848142671906239771556403430843792193839882777613037304364335745148251853003233438083964193640311970007007972436949801763085312165343603366565215565513834163637546075130795795894332469934595036337493227842720321649483047239124082357451909763465910914358,
  1080247474293936996758313650249107172786151722887909230836757265458046415293587367507838902762797929449084698599531327041247833862505383224356871137321122738829086074342594717802067275182879992244814750356156370389929601880721138394265569855327520886773334678062009444317910059030521914836779136536792917564763406931727490272966016737722400286680841931755229844405822920201932519445183562356739703165771716998038820,
  803382247599911674375362359496895272249069561170748951445438946296126504513611048367459556182886154265073638018863722172417596520947803581786181682530993533997006252417152619194337841592123787651436769481383602360758525755123939657853940096427720975490147103488261060801550805826648685245248716584376116781678316227755760132430160528025154181425057662922577826432869691257122352401317819837394474923667199015980443,
  1088855181339074589445169678112787698353201135453287911243183010863964507103995177922040610116570970115923709053811064239453987208306204059169608082046261189727438602922314477232891964777618738121132590923839111385923177581217621808962483061614162189198649464813857577345709396134773822879974589474295258382644328082020362758537324513592896075575758046823448742983483286842179635436228588963365838440393279490526760,
  1170887476644314486670785432001784703629326153743860567245339748635317242995890359454323888606781820997077849361851977980982288622533670695069026073401463369943630142710249625769045641250129329459117541977798125788644187882927695358581619602309954956507006971100384730722722430442970262491369387633138457426096090389473946356538884510521062069397163585716096641187515386935319702469393019177355674107255694739573107,
  1218221851381033968218889771344625138853875244805250473435582358170404225211300407141198211001022336891512081790364622046657303573218595186302533905707493612105720395316020198222026738258326921804452905699806893248507968912966677198970070799947878865629272628739015636894361220205882657438955053357400720913132801887754749338047634606916496702087106322491040121375137874654959150456721206667466599863309588921718460,
  860476523619928520026013181708308233266251000919026359922718723161741366395074331140279522658621057082045174280968098687520188236374922102072639179520292149593418346447817261648699933155521191065540564045491845083217777495403363242807089714154152805037693982021746875814168785913469414855614197280524445576591807737983712853889291092272366476556804514303076324467894406692277133194535049769047264392197422704429307,
  890577169128784532381070542640850867850589405366056304514841576883009950112290973168500563859465196926445820258381269777687545201343195155129447252201855605399857032772439961724208824659554021674422431342490481974018564234570969577277473259944336155101308958288028089306448226375616543912604163013536684053641534041461673299817432267625950016546823639353438697823373523183535466955211457951017372906389495305179909,
  1085389800286101042119900414891355916902517104420398300762103106799463415223647242173967861412377688430901996555820262439541751549077836689630595791781855260867510456900412280662506137806182862068328421507302129718129021044135853076006707104137743092307165241065970276005998978354751859673372831298108560026177454589246661875060463914100418538295397086297424946525557139591725585203328888687613439022915151450103219,
  126333228025167528564636880552982782637921183194181407586569995538206157812615780177739456365623677409333986100434419307548300475389359618826237467990269346]

private def model : ClippedChartReplay 128 614 52 4 where
  core := ⟨⟨(453871553/393700000:ℚ),(4607388153/1968500000:ℚ),(877/1250:ℚ),(487955411211/2000000000000:ℚ),(847263196463/5000000000000:ℚ)⟩,![![0,1,2],![1,0,2],![2,0,1]],(fun _ _ => true),
    (fun j => decodeChartSupport supportGrid310SharedP16D5N128 (by decide) (16/11:ℚ) supportWords[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(4273106903/1250000000000:ℚ),(2134570427/625000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(769008007/50000000000:ℚ),(38132714297/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(769008007/50000000000:ℚ),(4237611877/1250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(3414576447/125000000000:ℚ),(-25603516713/1250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(2485125345217/2500000000000:ℚ),(3414576447/125000000000:ℚ),(1694755121/62500000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(9970158871411/10000000000000:ℚ),(3414576447/125000000000:ℚ),(4237611877/1250000000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(9970095813457/10000000000000:ℚ),(34177293447/1250000000000:ℚ),(2134570427/625000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(4273106903/1250000000000:ℚ),(2134570427/625000000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(2485125345217/2500000000000:ℚ),(3414576447/125000000000:ℚ),(1694755121/62500000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(9970095813457/10000000000000:ℚ),(34177293447/1250000000000:ℚ),(38132714297/2500000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(9740632669041/10000000000000:ℚ),(29781773131/250000000000:ℚ),(38132714297/2500000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(3/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(1967942516937/2000000000000:ℚ),(99368907833/1250000000000:ℚ),(4237611877/1250000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(3/8:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(1226279327463/1250000000000:ℚ),(24819786263/312500000000:ℚ),(1694755121/62500000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(3/8:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(1967942516937/2000000000000:ℚ),(99368907833/1250000000000:ℚ),(38132714297/2500000000000:ℚ)⟩⟩,⟨⟨(3/8:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(9542472837753/10000000000000:ℚ),(198448823477/1250000000000:ℚ),(37329168209/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(16813406583/250000000000:ℚ),(8949109631/625000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(295481455537/2500000000000:ℚ),(-21889834089/250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(1187859282113/1250000000000:ℚ),(295481455537/2500000000000:ℚ),(278227402207/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(769008007/50000000000:ℚ),(38132714297/2500000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(1187859282113/1250000000000:ℚ),(535576143447/2500000000000:ℚ),(38132714297/2500000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(9740632669041/10000000000000:ℚ),(29781773131/250000000000:ℚ),(314023840731/5000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(16813406583/250000000000:ℚ),(314023840731/5000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(1331286496549/1250000000000:ℚ),(0:ℚ),(0:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(16813406583/250000000000:ℚ),(314023840731/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8767101563343/10000000000000:ℚ),(784583284159/2500000000000:ℚ),(314023840731/5000000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(1432814899023/2000000000000:ℚ),(263785128047/500000000000:ℚ),(269605132893/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8434977075083/10000000000000:ℚ),(1001199995243/2500000000000:ℚ),(212914906823/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8232759207267/10000000000000:ℚ),(1051754462197/2500000000000:ℚ),(314023840731/5000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(7166280495803/10000000000000:ℚ),(1001199995243/2500000000000:ℚ),(1481611486103/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(7166280495803/10000000000000:ℚ),(1001199995243/2500000000000:ℚ),(1481611486103/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(8232759207267/10000000000000:ℚ),(1051754462197/2500000000000:ℚ),(8949109631/625000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(4001079528149/5000000000000:ℚ),(6536494099/15625000000:ℚ),(278227402207/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(984200777371/1250000000000:ℚ),(740164576321/2500000000000:ℚ),(648178300391/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(1224427764023/2000000000000:ℚ),(252447082833/500000000000:ℚ),(1481611486103/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(1651284166539/2000000000000:ℚ),(6536494099/15625000000:ℚ),(2396562581/250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(206749835497/250000000000:ℚ),(1001199995243/2500000000000:ℚ),(188949281013/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(5751629049473/10000000000000:ℚ),(723745149743/1250000000000:ℚ),(648178300391/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8900357686857/10000000000000:ℚ),(740164576321/2500000000000:ℚ),(269605132893/5000000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(1478167079879/2000000000000:ℚ),(252447082833/500000000000:ℚ),(212914906823/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(8767101563343/10000000000000:ℚ),(784583284159/2500000000000:ℚ),(8949109631/625000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(287617124439/400000000000:ℚ),(131233723627/250000000000:ℚ),(2396562581/250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(4345930306757/5000000000000:ℚ),(740164576321/2500000000000:ℚ),(119525551559/1250000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(112903933503/156250000000:ℚ),(252447082833/500000000000:ℚ),(188949281013/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(984200777371/1250000000000:ℚ),(740164576321/2500000000000:ℚ),(648178300391/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(1576848426359/2500000000000:ℚ),(252447082833/500000000000:ℚ),(648178300391/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(1762598172413/2500000000000:ℚ),(1138402250129/2500000000000:ℚ),(104869027271/500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(1899800427299/2500000000000:ℚ),(1001199995243/2500000000000:ℚ),(104869027271/500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(984200777371/1250000000000:ℚ),(1138402250129/2500000000000:ℚ),(249940626583/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(4267577708579/5000000000000:ℚ),(77934087541/250000000000:ℚ),(278227402207/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(6975342633667/10000000000000:ℚ),(131233723627/250000000000:ℚ),(119525551559/1250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(3/4:ℚ),(1:ℚ)⟩,⟨(5751629049473/10000000000000:ℚ),(1138402250129/2500000000000:ℚ),(239316587437/625000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(8232759207267/10000000000000:ℚ),(1051754462197/2500000000000:ℚ),(847263196463/5000000000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3393355029/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3393355029/2500000000000:ℚ),(3393355029/2500000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3393355029/2500000000000:ℚ),(3393355029/2500000000000:ℚ)⟩,⟨(3393355029/2500000000000:ℚ),(3393355029/2500000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(3393355029/2500000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3393355029/2500000000000:ℚ),(3393355029/2500000000000:ℚ)⟩,⟨(3393355029/2500000000000:ℚ),(3393355029/2500000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(3393355029/2500000000000:ℚ)⟩],![⟨(3393355029/2500000000000:ℚ),(3393355029/2500000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(3393355029/2500000000000:ℚ)⟩,⟨(3393355029/2500000000000:ℚ),(3393355029/2500000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩],![⟨(3393355029/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3393355029/2500000000000:ℚ),(3393355029/2500000000000:ℚ)⟩,⟨(3393355029/2500000000000:ℚ),(3393355029/2500000000000:ℚ)⟩,⟨(3393355029/2500000000000:ℚ),(3393355029/2500000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(3393355029/2500000000000:ℚ)⟩],![⟨(3393355029/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3393355029/2500000000000:ℚ),(3393355029/2500000000000:ℚ)⟩,⟨(3393355029/2500000000000:ℚ),(3393355029/2500000000000:ℚ)⟩,⟨(3393355029/2500000000000:ℚ),(3393355029/2500000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(3393355029/2500000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3393355029/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3393355029/2500000000000:ℚ),(3393355029/2500000000000:ℚ)⟩,⟨(3393355029/2500000000000:ℚ),(3393355029/2500000000000:ℚ)⟩,⟨(3393355029/2500000000000:ℚ),(3393355029/2500000000000:ℚ)⟩],![⟨(3393355029/2500000000000:ℚ),(3393355029/2500000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(3393355029/2500000000000:ℚ)⟩,⟨(3393355029/2500000000000:ℚ),(3393355029/2500000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩],![⟨(3393355029/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3393355029/2500000000000:ℚ),(3393355029/2500000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩],![⟨(122591265297/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩],![⟨(122591265297/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(17766802161/400000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(3393355029/2500000000000:ℚ)⟩,⟨(17766802161/400000000000:ℚ),(3393355029/2500000000000:ℚ)⟩],![⟨(122591265297/10000000000000:ℚ),(3393355029/2500000000000:ℚ)⟩,⟨(17766802161/400000000000:ℚ),(3393355029/2500000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(17766802161/400000000000:ℚ),(122591265297/10000000000000:ℚ)⟩],![⟨(122591265297/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(17766802161/400000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(17766802161/400000000000:ℚ),(122591265297/10000000000000:ℚ)⟩],![⟨(17766802161/400000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(17766802161/400000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩],![⟨(122591265297/10000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(122591265297/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩],![⟨(122591265297/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩],![⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(553604699439/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(802323489079/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(802323489079/2000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩],![⟨(802323489079/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(802323489079/2000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩],![⟨(553604699439/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩],![⟨(553604699439/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩],![⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(553604699439/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩],![⟨(553604699439/5000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩],![⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(802323489079/2000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(802323489079/2000000000000:ℚ),(802323489079/2000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(802323489079/2000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(802323489079/2000000000000:ℚ),(802323489079/2000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(553604699439/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩],![⟨(553604699439/5000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩],![⟨(802323489079/2000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(802323489079/2000000000000:ℚ),(802323489079/2000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(553604699439/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(802323489079/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(802323489079/2000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩],![⟨(802323489079/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(802323489079/2000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩],![⟨(553604699439/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(802323489079/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(802323489079/2000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩],![⟨(802323489079/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(802323489079/2000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩],![⟨(553604699439/5000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(802323489079/2000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(802323489079/2000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩],![⟨(802323489079/2000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(802323489079/2000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩],![⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(802323489079/2000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(802323489079/2000000000000:ℚ),(802323489079/2000000000000:ℚ)⟩,⟨(802323489079/2000000000000:ℚ),(802323489079/2000000000000:ℚ)⟩,⟨(802323489079/2000000000000:ℚ),(802323489079/2000000000000:ℚ)⟩],![⟨(802323489079/2000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(802323489079/2000000000000:ℚ),(802323489079/2000000000000:ℚ)⟩,⟨(802323489079/2000000000000:ℚ),(802323489079/2000000000000:ℚ)⟩,⟨(802323489079/2000000000000:ℚ),(802323489079/2000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(802323489079/2000000000000:ℚ)⟩],![⟨(802323489079/2000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(802323489079/2000000000000:ℚ),(802323489079/2000000000000:ℚ)⟩,⟨(802323489079/2000000000000:ℚ),(802323489079/2000000000000:ℚ)⟩,⟨(802323489079/2000000000000:ℚ),(802323489079/2000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(802323489079/2000000000000:ℚ)⟩],![⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(802323489079/2000000000000:ℚ),(802323489079/2000000000000:ℚ)⟩,⟨(802323489079/2000000000000:ℚ),(802323489079/2000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(802323489079/2000000000000:ℚ)⟩],![⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(802323489079/2000000000000:ℚ),(802323489079/2000000000000:ℚ)⟩,⟨(802323489079/2000000000000:ℚ),(802323489079/2000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(802323489079/2000000000000:ℚ)⟩],![⟨(553604699439/5000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(802323489079/2000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(802323489079/2000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩],![⟨(802323489079/2000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(802323489079/2000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩],![⟨(802323489079/2000000000000:ℚ),(802323489079/2000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(802323489079/2000000000000:ℚ)⟩,⟨(802323489079/2000000000000:ℚ),(802323489079/2000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(553604699439/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩]]
  bank := ![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(-1:ℚ),(1/4:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(1/4:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)]

private def tree : ClippedChartTree 614 52 4 :=
  .split 0 false
  (.split 2 false
  (.split 1 true
  (.split 1 false
  (.split 0 true
  (.split 2 true
  (.split 1 true
  (.split 0 true
  (.split 2 true
  (.split 0 false
  (.split 2 false
  (.split 1 false
  (.split 0 false
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 3400285066632166051651134692498998297258804592486382948314089811355710415858243885068220624895079763832526071228917064917515842199031970378969434238271984564832089285538848218953251426334620047237734413427182338361385987672579154314577210738798721 (-1541861772468941112504207/393700000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3396101903405857919212592598723237364432992631011662311159713318375426279789474564794168109415544101932868293137042829116336840129399208215503486735902193415491043351726745830023575835875497175618036864291758062117805109404900409857830576000802945 (-48123904119369928399059/12303125000000000000000:ℚ) true)))
  (.split 2 true
  (.split 0 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3023772844657947743205615034144582509299701285684523402741890169658573930687058988607908861226673124145886462735845738956835510616067110916202140853610025827812255926598512010239717052367360067794031512150871704851752821643733304491643438782218371 (-7046615950463100139712457/1968500000000000000000000:ℚ) true))
  (.split 2 false
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 3400749014573878716682973912817473686591608735277920539065545839150334634201925711922657387518857788489907754769847957787848619552018684892785053152539203519992111746426239549439011137100415867823585610085835358657693942705899240699755540528058630 (-1542072191947051019360703/393700000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3399327815857077400742496557808450844345491445957265351180497523778879079140175622853442115086725900558904984614135842624111887117612720081395181750165875293720064805089426526677958438681175412221974010552254436115974958856962738954056662331773190 (-1541427733740696918150981/393700000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3400791809682133612403390225338715401704413247667017419121859411240363011974522369062602808933479313402741945489192810270413574542966452798638985369985093735422433748923897055330298581532480387951565651425658107849016982461686737110456884921979141 (-96380723472283560840051/24606250000000000000000:ℚ) true))))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2951172779812389463044099492661268015405792495381596147588126549083947003241186737564074340088136375231153637799527436783228383476886456911197800617484955291403369822323473305741206214491642617159676820432876088586318629432974843688056743558856968 (-437621256565592451798009/123031250000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3399555309755736128926241713391937615815664001763125076127469838861668413268382219127232969968884393027086773049793820845472009464919804348984285574217932890509218840695218683103640567762803864437144341610597741742133676433170805814260303828394114 (-770765434197638041236447/196850000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3399325575820978800858855221097948942295417709516363112665800323712587218952213517283162932606897359289123626236772352619829492563530924322624349947880870331966056965573119971412761957368668653173247285493956995285049339322769533699095747905507458 (-1541426691105124051120809/393700000000000000000000:ℚ) true)))))
  (.leaf (decodeClippedLeaf 16 3400582887245546757199057778217229710425881430236305244724012460550243688943390783589387729737669919469599183999503635414702227529814515236891116484901650082687242612646106816945518806312950745004938092281684831121784928298567896861705883871695113 (-1541996822310968844319161/393700000000000000000000:ℚ) true))))
  (.split 0 false
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 3400287332715195975284840862801825374130446334785393034675436965121065224059105393288542231597719223786966844301237886953329543562752810471753132873407430207957054451860827432842101741687599265967856594122551692081845781429960139163353688585052289 (-1541862819008909628625101/393700000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3396100028026798594272319664517458642412904144440036564321696236860435358397443508860764084905740592380376385939557120500325764525584479226387560429869711251406245606834056665867905114224320148679224934948743341974823319648429043588946723679989889 (-307992809257367970339501/78740000000000000000000:ℚ) true)))
  (.split 2 true
  (.split 0 true
  (.split 1 false
  (.split 2 false
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 3400565982787082167648333034518344226098297400596187259666238079418172292295868660890177834653187669268934119504597378186362661750282244411945092968827433054163784540521290890478433635959018717718349243676588478414757744717697494516029103767376133 (-1541989175469861417271047/393700000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3399332139647686242883576898830395695469133088022154986543559644372413343544049402824783952601586428184827058406457822911506059733803878772623734262228402232740020218435062595856177427260520739803654369736361558942835581998741075127712912318746886 (-192678710559555608424921/49212500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3400565071144484102190347680583466287116129246660052567739346593927456523957398634485248393950369044696276283333877735617604861976173397415154505092392676831344376777581205283523521742576077030473419642417888970983042639582313597796431057620914437 (-770994357852056333341209/196850000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3386109493074216403162629398193254979077249440914125284908137105337762095493068268782695628016113792127457955373674030821548243964058997743650516817602258395659502278574371441496409465319867264930127534200367629291868981589764712490746410932191361 (-307086769259852582049327/78740000000000000000000:ℚ) true)))
  (.split 1 false
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3399589222860390990110662607882961913669683873805335902424447275426974555170183067660318846150563343668754318523322952962789475387102157864189435885646751417495263186879314676604161851663792682028643467002251034229774818059627904161534521511649410 (-1541546262176833626817989/393700000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3399257541236217915922409028708468715808429478768827083970985397615166371497206802069786496412090723509593396567039629018211713278323425687669945316354902854860279819247249622581761675881274601270150327065263700648028550147840092547872013852745858 (-1541395830007722497266191/393700000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3381827690118777837906164439526427040892797809729475164037085118036687053482649892795923450838817189277540466080436874139018946142555848318822076566701233853262073013858875823207545623888113302294078651739380748589955710861053844900321888255688833 (-1533492266726889416162091/393700000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3400798842353605777655479316786659210904516713419621041319285971382766987987813783180959023275347256857541685677344869474392168023896732444849050039564309644995506352661991333311048459878896086752235149734749484566194089864616706265025518634619145 (-1542094763943932025893199/393700000000000000000000:ℚ) true)))))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3391386132526722741250364111228060228429284763931905958447599407965207500870036965300521676411004041322904358143441523738403758824446366993915452742010420040494010584919576096805727481146185105038466359841342580130938779563512029020424275401199873 (-768913267242677642934369/196850000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3391386132526722741250364111228060228429284763931905958447599407965207500870036965300521676411004041322904358143441523738403758824446366993915452742010420040373069049949665351619163845883153462437917233419231747216061798693590208468397303190343937 (-768913268343813524280249/196850000000000000000000:ℚ) true))))
  (.split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3400736798563061980607682248381091272320340351274066243221661692017921482985959998426954158811774657406774109223447520231734686995823532697402846791517560694381486395824080786480722552356748066929369157476765663659178976175099126761278600397013120 (-154206664783349108515707/39370000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3400736798563061980607682248381091272320340351274066243221661692017921482985959998426954158811774657406774109223447520231734686995823532697402846791517560694290845479637442303432706094483612602299366473775845818353434496457482957052926202289668224 (-1542066650244198091619241/393700000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3382345815677757994428128725341845028477207271495431454876449420085006794202574885960201541383248633010442521339203551725637432814667727202269433814142332252925128928944265040087731048794586097525751172825295636720728176065561659014904092567056512 (-766863605578156925442009/196850000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3382948437482129573913927019769236893329163630350016843746245709274789867752926947496032664751743497413069344369084218844899284891223157017102112933018983038725116744955524592389708311488179478871899959821773295163994532240646781441265248845840512 (-306800096340818995164801/78740000000000000000000:ℚ) true)))))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3387665693036352234096800407098830358320496585194685457046757263736125201666852199597433293232603320247069297961490595936745855653296096298439993613156740177918986034905217685634323005457813156180349473547729932081587854298486015587864252942733569 (-1920174369672721373556957/492125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3384571395729388095381069037054089557581030094210704117387858603314941849422724933667989916992008584432877788711097823840955632428627520897629467031862025465731822001594060432203229060070581459736707067009366150366113100061888243080205033542340874 (-47960512559486643725301/12303125000000000000000:ℚ) true))))
  (.split 2 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3400106905621537834906515718789477844435662964389650942529695657531492505146597542090085994058369420133362698022386865575216538109155373672589222362068524962796816551472915010298350577014684741706857806059731670184197504858738366264426605329686658 (-770890485881132430622611/196850000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3394349882613618837840243896599116255084440350091318505663921041788811523444605134328590108706076827524458660499122767128724668745410019233451119237437092741948910526873940248807800423142965414408091026509941913026250675115616870743762064568955010 (-384792610394827031693187/98425000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3377678596278712702740111460920764535420214683475083887262901242498855534984914752954711736822330209211649956374002230924435299917111367263187331210284840334071465632172056233513159306601705536340267439034630953239177173279694826251993695004835970 (-1531610840524392961583523/393700000000000000000000:ℚ) true))))
  (.split 0 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3400070309682950779148481707751898772080944877204549283380209926481820570926961393125716850136231758545892978370788720055253832435493024938676210863336208714900585112609265581063500300076258890550309683473308508975430684754500224153493798816141583 (-1927205473816233054926913/492125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3389275784099510691017631972313047806135952501952842833408524601073697141130241371598148531703646064601717194268801333660088811344391199740364436214805990866626993812360347305574876238631190200433697403855881529820852753366913099992275173995360527 (-1536869593503412873891287/393700000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3391562313970566436272628209480746006424810758052163601008627929152524777798455209206477898399174211298777409268731040125884409740363093213450523749886927591855984871149555830781941200449354771596691386757080765653151283857385015586256933837783170 (-96119152681886251360869/24606250000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3378238735538005785344895987864237969310440745242155098446962378310789013094793741672807365460890040295249628276908070505459183601231197569273338015259964290533907251174120477470539429471791380306117309033423934489738510637241867705298025120878869 (-765932430117372905246901/196850000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3385338998797111000662629747364476445293943545229062605233046535082247497550425336887620016019268931321878585284460974553643679938343688590559027942479902477945898150266435621683385450674980616099683804215237684909630089385697351836765025484607618 (-1535084476391850467624811/393700000000000000000000:ℚ) true)))
  (.split 0 true
  (.split 2 true
  (.split 1 false
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3399829271379974731048170682952819903752428425367706005096832049966364205677902207845300716806461979932018880394195890863236987374958969049520523041024485224611978862773635206199094102094918174544406016100196087908637567805541400188762209586897026 (-19270688903396967505983/4921250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3387884304931411684716714192882880530362915100796012743336373974183821663003822036927178131468552289339837176072528595083316214914774397486580462704904681365254864031555661638716916286119715271961533038977951697782886651680527206382244897442394241 (-1536238649150165969214801/393700000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3359139458447727467783020678975048132194600836697685379786848698137547108875321387751482177111233730660316351298245358007386149578740806183992257397821649468789878448833853535811577224861453094299848210096303590851850310637641806983797827667841301 (-960722595408024625120161/246062500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3382848052608596616616405913823260283992720165003896937677869909284755939351613042964605754559820947862826696826507624517080971436724487971486062095424970486244407381984587993457472839019826568743029300141297606602310662708605769628812788518965525 (-61358197449741036899631/15748000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3384943971035825415375427937310406103628890350028463182722365024299950741517860608120590677082709044833518913737869925720622319842112645695680687303522592962649877997252027929342747611258792148515465146675998691091859775732155295611196132239831170 (-767452665047276915266527/196850000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3377010179925679317431372888084862840469355920114113615979120538609027087700582140478706960894720817542818014530422975175807346676637034263475703662045555914926060315232181415933358024036375735586093864046923990385389346470435662388523074002178327 (-1531307766250511932290771/393700000000000000000000:ℚ) true)))
  (.split 1 false
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 3400254539628590329362671688468380152550104095088216349477093591320223031028476729618826359794492703918383847077374308205725232719999687774115956298628334857188108214673735729985717183544692042437936211760269484102657472131432553739874165974454551 (-1541847954738121149320679/393700000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3290578413110229186501916680489264620105649682551627670369538173454106531265019959050169482385349560322604876255682044430765504821772095631455820816454771567580282618405026828454941968803845812036608174239999605409095908699509524278187653597843735 (-1523454962992221896779617/393700000000000000000000:ℚ) true)))
  (.split 2 true
  (.split 1 true
  (.split 0 true
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 3399227743546721125811403465472135103859453967608747623457894675873744573106389445586442510897577412871205099111037374762894418199201465634661142044017710019049219390507352323201123242742443489890909495682856937340522921751396501428649051302744341 (-2466211766815737463341/629920000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3383525923997720753353710737698381457206365069217887046096839491971190373221067261255724900765945519978150749025423577975248560461894288608801546911732669073874411870629085160188870901982961138718152560836917799237490371947622208956423743203791125 (-383565589712178649909269/98425000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3033192561109370900051502047317383555125079971013714467982062589199587709780349802596910454405764137397448060556321967716008063858945448976716521592646479131341192818430108022670269174832874590730402261907452078680826614535974128805321345488326786 (-1921709737486371342289047/492125000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3204818657124343665308869145919124265997526008295620819185855284795673384560107086074634963863211989582752661360614099802432981551985858545626926605535423350389957793509720005519795432394273626049307048075357654410403969356851789402722329489395991 (-3832877053094880712510299/984250000000000000000000:ℚ) true)))
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 3124009641385556807088453641412157475299211521632936107114332544991449711662807134588342479663309900269589875223533277884252971207765849505479895749888570025997918504274151108630726880862038936430511995292174461592937333482584752299417181998371095 (-307062159064364093987583/78740000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2757076725411317391002155670744159702913832267818284546405165494487137699370648300926961447177792889802774440877076884081315872215941527494840709118718825358742046998435973904803987653877851754965471757858862351406404796489022706770270330816454786 (-1540837895929388730875541/393700000000000000000000:ℚ) true))))))
  (.split 1 false
  (.split 2 false
  (.split 0 true
  (.split 1 true
  (.split 2 true
  (.split 0 false
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 3396105680210907400037199334235993917508253292959963263044510305852457490203874326039817994490161583605488108437808541626516338919861033862540626718443389148205937518828887622120349529878886971920065793086920047823802862218224414793442739505774720 (-1539966653675166035552571/393700000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3370363706305049399271286553785773429276278402754883846730599544479984597260390893675594707441503422830093537043255742629884466555429005977515891675830942838245809356851350507968174675885700912471412230676576211611900068569959217479174370469900416 (-1528293919037706365677071/393700000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3395363759417524104391153809508527954315534031383357561769889859183226420955098400588911135662270181917532592221888597096069112139485472238470924958708424160601078969855727814782685639959717216286995372203348431317121215395874939136465516089290882 (-1539630228082000284140319/393700000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3332717868008343072114820090449580420835841487676313114239194872923269104189985989496759832678289761791080115278422330548806721146286396952893359915207601728833370035515103585956563101115083882694761352992264995078278139921958506477568564757983515 (-3778058465216385616937187/984250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3349799315371665233740899576664704913807894255056948837730049139593470697661230122618682237998328484899570733450983995517499227414516745798262662221910545975035778513087520610730744420893711074870005698205378590707221719116936095169128910343983387 (-60758759280698196160107/15748000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3260086729173650937913916266284692655216646977409343398750765890333619834193634758891304841762144528336774157612966762594221621130559327899426264984713576347328290929137798202842637858154575646058618672915506998569409762273748799806521476588851485 (-3831513222003853603635603/984250000000000000000000:ℚ) true)))
  (.split 0 true
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 3392047047363519720331478477617083364180499084105562617111591731396411602484562455524653891106624071902863343766422783192841751861174132343047191363752637087728195411535441121762829667760115045277084156371897546284980869330861641867389965609554202 (-1538126254688145426031233/393700000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3011079654058607351220057914117156306570412467058125224588221081684567512888727312991190412882884122667787807599502048981709852153319593267179483769006638985191744215817776041766028947584856302703831587882789014112325426346933998480615508110037274 (-1534062399021465435545967/393700000000000000000000:ℚ) true)))
  (.split 2 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3380010708279680712617671056446377032337883342218553807613705845988804047868976267344884384484467221413223678339833596266426888996303385882601292938703147016907702692243337277072281953066436265278441047821263599323717093442498577136774346269348128 (-153266837713154509449051/39370000000000000000000:ℚ) true))
  (.split 1 true
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 2372069791659717912404754030726973011310341349009523784038729284807427323439381468500590734005679228909416442840493986996335129241580366764379414123997289141072865796718054922049268828289550438409127301957841164920628620971165993692464589367177505 (-3843441799651284177902613/984250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2478237813272305752203162142908353288976602517897495752554048400802273980626609772832718839707035802977118683012459900068148386566198498878570372278540546921741670874257222547565713384654831544300961336805251244215530044917901730560678301176889633 (-7703879481838998384664527/1968500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2055497289112186479218840198694037776151541909662043611223630323702179670761766019204714511545421764007191875311474599075525436645422813389879157167517530643445416248216287452610339694319477744696131447383512017597650659476874207908998656300429604 (-150044568346330847454141/39370000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 2642627108013887332228046344158495287680905726890003841477293417233948703172344122667326941873512742192801956992439677499040806284599382219218601754756901071885079045354053451530263865833652302695782974342004215160106532274193717089441415476891933 (-770788846710531677302449/196850000000000000000000:ℚ) true)))))
  (.split 2 true
  (.split 1 true
  (.split 0 true
  (.split 2 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3400499667299792809213193554140567441811603365943091037105356415526543552725511935375407732052983151142815795341894533084627141120486750670496815427314769879439612690140257415771333352390559881467038727493667443117238186284724174307646894753906968 (-7709795706049926238299393/1968500000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3370811583290101263101941102802295666362120735599968735162379233510558718826028242508892905823858105468520039720269797316217257176009449003655231886809857872739687462715883318139538819793061594884495807740290565059160757893567258119564914616066177 (-1910621268815273011547709/492125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2797798576069159988610605540040474468935795962012217072635597170381441982904239949795721729612527938048748753366480767039783702264356317441253080695411555867437144010411140613002241183655918063071870608259089315718329045608212153773238765602218265 (-479770195981333412507247/123031250000000000000000:ℚ) true))))
  (.split 0 true
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3102976718250537990003345781704745363663670209782501043793583664792817935162422705658105914937304341876052256020601865124790834088420741179608776380627521045953612393416595230273756169104081508024765314683475013901588874924499567980982335269113984 (-1541653322274043513981527/393700000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2406147877577794266705789189111720164540692115911936063206824451800748900804828254464713401465693554116262198709214463777065763122464417758145929078393017023856416509557091456532353972765672935987740463994389409657034213211586217152358677682614403 (-7682951004615582835005513/1968500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2957725666808576291248417297443344003984332662595087004244698852579200407758085378804621105667278918685901232394609185729409079814606590679530477516258472245673607213738939725234677798357925798705843905068542038474414448136877700304438043146277150 (-1537950577442168610559569/393700000000000000000000:ℚ) true)))
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3030508112267646446125607704028982486900908354862730932635284101633497801920908233470466076374962674311337725515987279054799619294257676404300259273115602900372608927023462552975341155740078654814986217203946857694614621925478586539812775933858089 (-154013425714369739355753/39370000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2060083085803742462146807968871451193172742087768093919976856589270545362560899829273004889522053488750684999973356537688635246873388081106041851731946301443173724139212220274638323710365615819909129121616699879629993408596386622187313499833192746 (-481888097706376853241723/123031250000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2783978673359183300061872907813244106949445212318346773890297964164301276868207021916390939132911163394527862817086833250994956559712752183611132361530694271493371366913818160761513236042267996063773846129576554221685985895956443799489479627591971 (-61678564944709416749283/15748000000000000000000:ℚ) true)))))
  (.split 2 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3300354399489047175986378767116946410043908306513208093349250766761552442737747911848851228493048777781602498286431016696313754884951708946885531817180478560393296831719940001564477794005786940214290447311174709847296235688325724354164082363420960 (-1530615853554275686653657/393700000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3055818905271466112574406429616333694101532673523334852409037462507302696784902818169894916730902684081055986915865772237287819435030072414741416267218261954024924794316713181858582261415575372398587796501761829978838451183612075833197668219777153 (-1920129235858142140518621/492125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1892710219260486143763112501874718420142200219485020880302948258578352278052861830023849493406993753665061660195893770449592299120613395897607556363530510474568498964887997774360526050077032689815358088775675367887115180302664190703154616193630497 (-3845101407150008493790329/984250000000000000000000:ℚ) true))))
  (.split 0 true
  (.split 1 true
  (.split 2 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2176291886899541107422760631867638697648017026260139012576727243052858607939110606944725666646666807830865853171408456899807772637989631104519781749440632068020454564015835441958535623954388275933490650943596975210701371964867637780497784060109099 (-7708865633199273740861403/1968500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1527833864800162775572904329051935586560486462462782772095073131823137192693943941902754296732182876378019047382934103384618982991060298966005201388450419538169773490407697099836212309800045168501443534240432013181038362467837470065869968077095212 (-1541397528268859408415921/393700000000000000000000:ℚ) true)))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2569199063313671359397150745065029534457781438762366929404823571229062725093841148372301776692752787570313700625925243938963032709725650077349510821465007126679563228563933744962047832070895359432377775558845199044265044067784114679298789321822507 (-307256932661524275205191/78740000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2037376985937766692414023937538182108365691472857208198903699212762894819861265287065564218451471624744067162517211325822337575020716614977859317828151961820041796759184192079342920130769036096064271788944829557616823833589317467629770920393216301 (-49675854783501343417041/12700000000000000000000:ℚ) true))))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2553694913926901852892514228279497532535998954697334846926465569521650039907922287806520116605805012665776494217836297394776423966231216097407270153179089975148056323291769230256895854630463125471461523854530185417576719360015580889583643658199342 (-7664504566231785786383631/1968500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1898440466022948424678255833477923462229847005033992609059834161124551244292591380346052356545630281226135876050420900310504045938988561577388621446973927911118828070652205650816373358476743105587664409143455775668643611090861892766019468363649326 (-7621477145233964258679171/1968500000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 985460357851372770659463360978994670098761859533575302548281989225965235700896914985438435543763953675643493254056170457741135712339550009516963597676364096811902944533194856294722617151842081380179814450460954304059975897727065472036625960206642 (-480723109461024181169109/123031250000000000000000:ℚ) true)))))
  (.split 0 true
  (.split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3180581779101256992979322674679660425317126604647527716208237456400943916486822591664705452999952339128914282835648600151870747489623675392714200352281045679662984265718562955017089989914869003496103068100798491644295165143266908510831833931927834 (-1521581488170543016410183/393700000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3096445866958296470201620846624910914732474368592498119129810876940239662972873493748037121878877053399191712195277350971626698653190311056778007684899829404233858741080215016317272066332619218498621468518250251486239857527668950535418169440948517 (-1524830890821492331937121/393700000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1341742344974861427716832328781693251453828934736692849368053180347295781967599211130759230885184117429879062014296766894468824708171028166755005830236487790166023216889442243830065758969864647783224553389556109135445759239910144591591015285739801 (-3832497845624329279100049/984250000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 2068313134711386974335519871352894022813958804211321762270735270433306615726125322890909461613887688143453170062198855158502144368279425589965804922478800206816933319045127661379011489242107663692150649576781208633658318438550724562854581546213506 (-305958721626587957608791/78740000000000000000000:ℚ) true)))
  (.split 2 false
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 2770545541533244528447098037286100314619657313504160891706159039335600403734385175299051065264202490376484347666186640669385777761136308076673494460354018514746310373285729441873448538650224159925994426318329573604035382090432886080799146970272029 (-1542045178767950437325439/393700000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2425136845913684767475349396917149854820837990469713355167763926733034626891992257596432695263781522929988586922561552891571616252128999506734388789724701693189813117697455753086946274497635651376873236035809872679100860397944887624691014454300957 (-7598649347712568269066891/1968500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2052972924710713957610346688643722016261758238867028492812888369976808225991965251578954557402279266459219768393443141742927459478927045310443369470504149982473170238918312818376770463901952424958204868078727340408916871476829765960029657606213917 (-304109507756487917419821/78740000000000000000000:ℚ) true)))))
  (.split 0 true
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 2444401052173450723197889409513698405373226774757511906249563212399720383427859422775174730138617144121223135249946728335796447168299582911635221761264375256495531231056832627105180996697078390746277131764876973026778014205947650000568410041831707 (-769621107594139696470411/196850000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2171985495640880985096884238905781980108842220951721481858602307152082546034106955040967405201477779854388108655515311127964359031100340974318938989876877033206777344078250824962393138397263836164257443810142681769401842159036183569525386718769282 (-379110867115324701282489/98425000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1888646116557508746747728588278816250407889811775074794183899472004140914010976021033510206819340882675624631432108344130094316517791615452203865693348095217382544634799826022554458599632327863150723271374865801887798741767441111253823365032005917 (-1527704191926996308488449/393700000000000000000000:ℚ) true)))))

private theorem cap_checked : ∀ j,ClippedCapPowers.Valid (model.capPower j) (model.caps j) (127/40:ℚ) := by
  decide +kernel

private def supportIndex {n : ℕ} (start : ℕ) (bound : start+n≤614) (j : Fin n) :
    Fin 614 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le bound⟩


private def directSupportCaps : Array ℕ := #[839061508532649726585108, 848865880904864709804918, 841711714722938506499290, 821981568686350406007451, 824340572120916660163740, 307960704760125864694717, 442793036526606373811434, 483220445105662568305822, 280589213513876758922684, 820309186530228146827236, 781879751801628154574395, 467903648992668487592678, 462314754006975103577833, 845854089822968381410074, 833034176598804064680217, 283836921204536935519104, 285892075761119681889456, 290425741407197026997928, 877043516114728927341013, 268392655413854631417150, 427079833887465534573064, 428885344717560316199834, 267689877932933765061404, 410856084932055260676817, 864162140469294888465713, 863300491685759620963660, 862622880059016002075772, 858040560018512428249980, 813271084490310309830912, 438211453164538621790056, 266693807788175371049769, 856007110219887190782422, 248269545612540201685090, 883975330631421417862999, 902243928004680820802636, 434468907644371683207790, 822006716416049133016979, 428712118334186532136321, 901502493676860529049794, 878925480469423679201548, 302153709155598976823315, 928366390959776989202040, 268855391155159203139506, 860984562777525366770325, 841019493324055930159744, 473619905916696016914255, 229915143551923972761411, 823961533362098574181355, 908186679999180943301970, 904493980456628732781605, 458752676804637670444528, 453185146769624201125635, 455899934738823024067787, 847860551255436508173181, 901049771540410851029546, 233873159203511787190295, 868718195641521243444546, 258935726635730530480068, 254761015925484119836143, 431547602902212737240099, 898146609686342623526130, 825796710902701718959682, 483912666377767911559324, 280589213513876758922684, 845854089822968381410074, 834028535360061116039343, 283836074527840812733105, 285890670638093387481938, 290888873575286138621722, 875655380657548161403802, 273251336982497634922135, 863242485293674091950730, 424815225927390271790602, 370702945223968627574615, 740206271671975049088554, 955735991411400390740746, 307231752483161784592786, 265186254836813903798025, 855296640348976925521788, 884022366442633322367550, 261824443711710914956434, 881758586858128624400373, 853094163925320735119387, 427784358729695984928863, 266485903621190512284524, 429428046630483509886888, 849273561811759168458831, 258548309075047572692441, 259568644825217393764021, 867657526067009988265587, 427181362713693833888497, 885189266904643302889212, 861788146941938550971785, 860172903823936074791049, 445334904623834957278352, 864782556391097748190684, 908381217507237621421871, 232609142779245291185295, 829272844546364872233567, 911216521561394942970596, 478777986607916127103336, 903945009649102306342689, 838740906130536766484905, 859991014818540219643638, 862403683196972335710615, 255585246775441299288280, 444584100300171699346803, 897882516015315931498616, 238379785132592557161212, 257263414015235381205999, 872495168989504953453297, 418947521691123094562039, 875868779363401426473585, 816906569251449385367654, 884616352710194180923576, 261640498523268441390646, 257350891979721007292897, 257035063523277553573915, 868543347966324378157532, 272245485723976089687398, 433570456533100202679644, 258355970261037196349635, 815130263536816830988177, 806672949716896820869067, 804421928700796040943373, 811754090975399475132370, 809705119423342415563229, 807228459750281177873076, 909993883854222831234956, 389868626551556022215054, 237513094741027353927043, 408507530187550841855614, 899938861750137128251368, 229066017278197321040457, 911936466738000466737332, 914293148741448550612196, 906814309131962519902770, 863425982708991136737821, 832474810067322527893966, 224766990318950734490963, 378766135519920835641635, 866309093054205329491397, 208155823420894521295061, 374887851736792945140059, 869905203406875298112046, 220013170736862116271911, 871650636428584002909774, 221667648746572860026722, 904819770172949259911466, 885401765201561217729296, 879321959972301697229758, 900219649002146176528932, 855832981895100182262248, 370221546079627065038503, 387173131982282750170934, 782604290288647654650747, 404205745342476352134063, 697149951957120109221524, 766142155625476531856893, 356613650549171052905661, 1005291167847948748604068, 190797437356195298007647, 245337234253048524863803, 257495944405499500178234, 355338843709825870978700, 783729744511512894252635, 754942099354780490259156, 775176670378091838335991, 593888804073162877795369, 1035853478697120670709556, 579654944919359765696501, 131216885912748193981088, 534880588283622610447532, 145487171519408010922716, 754279174369821393001053, 1073676797488926244133346, 467351831883564335219981, 948927375831548213876869, 799520156562424747156135, 930797685467277803525778, 822117796207202930265749, 801108792220333463882976, 1001061711736671252408980, 167134840491822578905118, 676320226833499570906501, 166513036766305840755649, 794877576523776563202044, 782302661489057311316234, 604919975218560830292297, 718687421043156738927930, 140103927415291654634388, 135392783906142946759872, 1088094750280249236742050, 1115477067070547669732510, 698987019472263479660011, 507313208618654083704844, 906910357639263105103173, 179604603672082546820676, 930164069135329479867292, 1062462405280281112315224, 647678949209005959337885, 702363943589695489216171, 635856516557025658223766, 102600905535989012575781, 867074020686263834447054, 96765536224374354223398, 631016065170359627194822, 978760412695332133693045, 961310711636476629467104, 966482915607579443845047, 852488631526107320677936, 632154355843396001244266, 145862843061863463357018, 174528704819746348167385, 167871880020653573259595, 442791727729164014321668, 1136041654152606253512810, 1089650002320930789896424, 58748801017157314185754, 515624313849282199501208, 835500711156624472711110, 1095941457729967726280181, 272026573154087600214990, 266392425564632949509419, 1112503107627197912969716, 1043339469662323196695564, 1043906832814898087915798, 1068227585971004714058742, 1079644520534973227748084, 91773096947622479675350, 316884964912869477646159, 1136041654152606253512810, 1043999340822064716583055, 383036934234576812357854, 84204347761321375901875, 1072966763357278520643026, 131266134147769323715992, 48901152111530989057090, 1169073128570595142475975, 245131939806269116848774, 1151042712093166863025631, 59654883277548752002903, 49780523524317823114068, 1113599568695559227799602, 229809199475440480388635, 71379266286112569718263, 65425165424732338252022, 660980346970503697845023, 65889451658972816195470, 591812804960539087304821, 1444451110302402607095721, 1185165927906145366897438, 12350621764457677659855, 278168167297439010350550, 1135496920081506092539864, 1124914758015835459278705, 273753684855459025265841, 902709527026580714712357, 84288293363660918948971, 579598017707330944373646, 1292211467767973622656802, 914979638915696165838469, 45808729578725574261290, 1531608554756060106389240, 26883051671164321681008, 743000354294098932190182, 200480519778621111248339, 603100643231717769487715, 703823332306454956546861, 161982813952176448156605, 331000884912059342179627, 166501221024599557916074, 383324407372520498495220, 319267458152770676106315, 743543044490720931087668, 576121776116722510109969, 334197122387646057210666, 265020312156694343864001, 540670159718723915025643, 520882757497730430995103, 446449181096232281013342, 135535352776748199208787, 757668386404626806087820, 591283728699088818994974, 204399978159990783172180, 149711758411115332604111, 865423060002069248333397, 186615154744231594689023, 40899609246323241121947, 922058449264511494749248, 35657599020157336704020, 898879394557918865528431, 39077650371689279942187, 304108052568497166620933, 795936114338701025745113, 772563495297792026865002, 921444253896244533340874, 27612511921164404432724, 17560369728444265618163, 900338801046777337884360, 224687091079298661606171, 31874647076515120235039, 857340083243965419860126, 1024752685660522537445058, 10256430534681999194, 997627463627894834381684, 464381004749394584835671, 1227387878919349606682337, 49840908481422470233222, 399156055497353461291573, 587879053368196496603111, 551277110224465946030804, 566839785165921710468818, 1068467072825062572536554, 16440251607323392302709, 115347369861509684206961, 578641611658141453267547, 155016623202525081527658, 91808441044381292404853, 657906935908722854463356, 330881954457443914756666, 715517144143869105569392, 311415343637155673669700, 138311780781562086295003, 1103311490432315444570656, 482744321334095093460986, 863152092406146608418619, 807353394061497550986174, 521331541494422181462500, 81006285286677633528381, 75785262805092937726259, 1063172658376735084406469, 1173176894851983481266002, 98954955547685324387855, 265171286723701598524559, 1128996207255569244815216, 1098301578722056329888528, 271465949987500994118598, 1119634913932043991768315, 109835308908422189866629, 291564452018649875669178, 1155395551827483533137180, 60694606307200715498735, 283320468662426482891781, 1014731541179999705185104, 74677328285679044547492, 1052540304766078519800032, 1071519590556255668349489, 1313195266323816230040962, 17626665956872390884475, 1254649443630871337734674, 279491346921139893903084, 1165123506985693870205039, 1192262303175892627438656, 874563962355660855678905, 781891530961788687563622, 250386437793965472259577, 12788592599528840855280, 44742604602036273240219, 22084148524619526152796, 439347731984729392298636, 1229253720674309297384153, 1033006265559840411403824, 365005245231907711384857, 1047154539448405356916236, 199539840967545204940, 422692031588791163446200, 920101623182148616350459, 1051823227186007638935315, 1331826477432256265229785, 7009304444374040905819, 1064909404596033181406552, 214671561225368944796, 129415515997530283991962, 581011207606976673486507, 244181609403480850313530, 1290210968838807903797309, 41119964887888229546121, 705739055080352485432871, 27571440162794942168160, 766358767236575266169509, 725532224173169034392422, 197139801079225458434324, 86686466746218625552533, 246359047034264698471582, 837587139825821763850998, 863217791303060236823558, 16433556331934527524781, 950383784991769125405185, 1062375805445832621222782, 44867733780654133834, 445992393496632009397484, 680898334374461549588467, 916412057989348108460379, 1960969209075647641578, 1109751061541288645823521, 207213928709594376853, 420497301443545252109604, 414658294401410336628031, 420035628391284441342130, 433871983587249034384873, 644223090943987372492950, 617394986031829135902956, 1092798053398653377774364, 201845756424132490189, 1107701311235495915498246, 401930293355876714366855, 959384595112573630681374, 541132864107897304373888, 929991918434569423464670, 21837875814450778307233, 21226611368454266150833, 471802168572918274391463, 523854772450173393103714, 58899528241499887037168, 6869773061515319552, 1380750683775334042301930, 1345776110161990011083042, 102027181463115847517287, 1371173133303565126095841, 105384669603741717301015, 1353177359193383303676546, 120921907612615044478420, 1353616750992844475854754, 1353474920932345815703759, 2734393208992852511602, 1419755767856767132935004, 1402561148172685805807967, 1429467165654305092989976, 1429809747757842193753844, 102279385297630260667769, 397676038263999189088, 47279733002150986940045, 1508027669194263654900331, 1522368267106589714238533, 1643045910437530555717273, 61467349820060667585677, 799294174716274337, 1651306431224563550118207, 1582795024994608961031756, 1673144602344450896765826, 1579214358413491803496873, 1177903084110146309792382, 1148574522249685334151371, 129649628333216891343662, 1071242744607944795999358, 917967770141983780591, 49531966353400846553701, 1266699872601105684401261, 48893279825273429904003, 190529363621318549444, 1215500912944603265492591, 50253459315250629259404, 70356363741586870222, 18690034182793375966621, 13341706623934868664689, 1330034029851008295462335, 1445761875727750403673999, 114919526822651469732668, 1264665506198067639445110, 42470462798310360861335, 4150904400303669864529, 62420020800502878547490, 1162171285782369347962093, 2293709941617719117263, 1237292610614114387021633, 152689054066311460883151, 961614759441511080002939, 1329663131754604242626724, 81263100972763745353745, 1283092719595847865897894, 1240312468279199551582291, 82821444939875459910, 1605325850808763445077851, 1155185356201133367005883, 136920908423995799975173, 1086042005415763861661611, 1330410711086573846828016, 156842435581156604253, 241434394381911278148834, 1321273610131981758220732, 698408750511026798882, 201630626563512905318863, 269997882086059341465763, 1424848958194943283616972, 1025296162223385009857061, 353948941797101979189081, 1181055423136801248188678, 11615961401413608486767, 1570739987661962380262211, 8326407270077146510696, 2714221036408037773995, 1538818034793805536990, 1646289330577811077017757, 333007205262704583572236, 1204564502113562994708908, 240776384280064416224904, 337336496704058119275863, 1735096982566323296397633, 288881494283605687912912, 923014443510100014531516, 1209640540875498408199629, 261023749485816305, 345146564531663695606164, 248620085186325560713356, 980694367361926053391242, 1174388885008233360728524, 94603415858519383208, 222058054900697286411219, 1412226470129512236049489, 1336099222497189150991538, 324305275807742978959778, 1091122233100042099541307, 210227403732360681164087, 1245886321329190330567172, 78930298131804180763, 1231463849767390436015892, 903189724086447817805010, 1055016550896883692785621, 1074909670761054904135649, 1394373712073855608092782, 1306999429729470759364728, 273920246659128572199425, 346088250752355906098922, 93396758167475959239, 1170948914048156881279454, 1195231508054901761604204, 1237072672968442776677795, 320598921532338134866251, 1978709752315697279335, 1368433644715005333684612, 1353527612641360830091196, 335017213292314151131331, 323697649998683460431206, 230287319173053684294930, 1257926518823771422401364, 441937154926319965849671, 1441774098087506103772442, 1032617536943760340693648, 1316107653680157832182445, 1156303784183129998434846, 482691940102070787709769, 1454532437772409145654206, 1560028698634369043908109, 1539164405931493480866414, 922772828560032911709873, 4129393562427346554756, 1128246715482534749484308, 340559795158020674995920, 1675708195354664094428750, 357223310755602009361498, 1584935371295172837225440, 1589633220066723928787609, 1073670330001252749612036, 3688723767054689530624, 1010192796027322611840341, 1023411005194567573893618, 723087994957763205410810, 647553064323686789904973, 1756705938445633002223895, 296791598107068770244953, 7668681497758387562654, 318802112669635359241771, 326318133937651918496471, 371618635316822976201583, 1455401038053545485798023, 391011094857931997460188, 2007729634408824769227, 339296084379570422287156, 1385918764523074398341201, 38410181639421718065661, 454623056862274861583010, 480820567772333608603435, 1609004768181242449197224, 42976309126609521601772, 476099516535187368767064, 1569026566545808050163800, 1053149192061070001001512, 650318060369950283551423, 563618255008779442739736, 1638377947855660831839210, 1437755411382776240983476, 49745687103011629479499, 1432063833707824272843518, 1312306744888184032934396, 923828778240959026359604, 1122996436725492011152156, 1571502088498198452665666, 1174638798988921223561445, 97165494807032218472200, 45079833703905917985175, 563104880863037265673207, 191736922270753785907376, 1085819118288959821985150, 1107601781614080617163699, 52756902875818377167087, 1080582458921734283613290, 190653536943619453277141, 46801593471331903743449, 1194794573247735145323927, 1045611516230274999562215, 90761644621501946499492, 591580294836115760695, 790651464192415717927787, 320941520728753085140975, 23034603445643790415360, 772319598476597410821962, 1223952678078625017593100, 191970712702277809198, 396514984617651213408761, 1317390693184357390744818, 617272597122099665961475, 1134519400212646105245490, 817328706039365251423181]

private def directSupportCoeff (j : Fin 614) (i : Fin 3) : ℤ :=
  let word := supportWords[j.val/16]! >>> (86*(j.val%16))
  (((word >>> (2+28*i.val)) % (2^28)):ℤ)-100000000

private def directSupportUpper (j : Fin 614) (i : Fin 3) : ℕ :=
  (directSupportCaps[j.val]! >>> (27*i.val)) % (2^27)

private abbrev directSupportValid (j : Fin 614) : Prop :=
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

private theorem supportThrough614 : ∀ j : Fin 38,directSupportValid (supportIndex 576 (by decide) j) := by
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
  by_cases h614 : j.val<614
  · let offset : Fin 38 := ⟨j.val-576,by omega⟩
    have atIndex : supportIndex 576 (by decide) offset=j := by
      apply Fin.ext
      change 576+(j.val-576)=j.val
      omega
    have valid := supportThrough614 offset
    rwa [atIndex] at valid
  omega

private def packedTree0 : ClippedChartTree 614 52 4 :=
  .split 2 true
  (.leaf (decodeClippedLeaf 16 3400285066632166051651134692498998297258804592486382948314089811355710415858243885068220624895079763832526071228917064917515842199031970378969434238271984564832089285538848218953251426334620047237734413427182338361385987672579154314577210738798721 (-1541861772468941112504207/393700000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3396101903405857919212592598723237364432992631011662311159713318375426279789474564794168109415544101932868293137042829116336840129399208215503486735902193415491043351726745830023575835875497175618036864291758062117805109404900409857830576000802945 (-48123904119369928399059/12303125000000000000000:ℚ) true))

private theorem packedTree0OK : packedTree0.checkList model ((((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 false false)=true := by
  decide +kernel

private def packedTree1 : ClippedChartTree 614 52 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 3023772844657947743205615034144582509299701285684523402741890169658573930687058988607908861226673124145886462735845738956835510616067110916202140853610025827812255926598512010239717052367360067794031512150871704851752821643733304491643438782218371 (-7046615950463100139712457/1968500000000000000000000:ℚ) true))
  (.split 2 false
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 3400749014573878716682973912817473686591608735277920539065545839150334634201925711922657387518857788489907754769847957787848619552018684892785053152539203519992111746426239549439011137100415867823585610085835358657693942705899240699755540528058630 (-1542072191947051019360703/393700000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3399327815857077400742496557808450844345491445957265351180497523778879079140175622853442115086725900558904984614135842624111887117612720081395181750165875293720064805089426526677958438681175412221974010552254436115974958856962738954056662331773190 (-1541427733740696918150981/393700000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3400791809682133612403390225338715401704413247667017419121859411240363011974522369062602808933479313402741945489192810270413574542966452798638985369985093735422433748923897055330298581532480387951565651425658107849016982461686737110456884921979141 (-96380723472283560840051/24606250000000000000000:ℚ) true)))

private theorem packedTree1OK : packedTree1.checkList model ((((((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 false true).bisect 2 true false).bisect 0 true false)=true := by
  decide +kernel

private def packedTree2 : ClippedChartTree 614 52 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 2951172779812389463044099492661268015405792495381596147588126549083947003241186737564074340088136375231153637799527436783228383476886456911197800617484955291403369822323473305741206214491642617159676820432876088586318629432974843688056743558856968 (-437621256565592451798009/123031250000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3399555309755736128926241713391937615815664001763125076127469838861668413268382219127232969968884393027086773049793820845472009464919804348984285574217932890509218840695218683103640567762803864437144341610597741742133676433170805814260303828394114 (-770765434197638041236447/196850000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3399325575820978800858855221097948942295417709516363112665800323712587218952213517283162932606897359289123626236772352619829492563530924322624349947880870331966056965573119971412761957368668653173247285493956995285049339322769533699095747905507458 (-1541426691105124051120809/393700000000000000000000:ℚ) true)))

private theorem packedTree2OK : packedTree2.checkList model ((((((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 false true).bisect 2 true false).bisect 0 true true)=true := by
  decide +kernel

private def packedTree3 : ClippedChartTree 614 52 4 :=
  .split 0 true packedTree1 packedTree2

private theorem packedTree3OK : packedTree3.checkList model (((((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 false true).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree1OK,packedTree2OK⟩

private def packedTree4 : ClippedChartTree 614 52 4 :=
  .leaf (decodeClippedLeaf 16 3400582887245546757199057778217229710425881430236305244724012460550243688943390783589387729737669919469599183999503635414702227529814515236891116484901650082687242612646106816945518806312950745004938092281684831121784928298567896861705883871695113 (-1541996822310968844319161/393700000000000000000000:ℚ) true)

private theorem packedTree4OK : packedTree4.checkList model (((((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 false true).bisect 2 true true)=true := by
  decide +kernel

private def packedTree5 : ClippedChartTree 614 52 4 :=
  .split 2 true packedTree3 packedTree4

private theorem packedTree5OK : packedTree5.checkList model ((((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree3OK,packedTree4OK⟩

private def packedTree6 : ClippedChartTree 614 52 4 :=
  .split 0 false packedTree0 packedTree5

private theorem packedTree6OK : packedTree6.checkList model (((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree0OK,packedTree5OK⟩

private def packedTree7 : ClippedChartTree 614 52 4 :=
  .split 2 true
  (.leaf (decodeClippedLeaf 16 3400287332715195975284840862801825374130446334785393034675436965121065224059105393288542231597719223786966844301237886953329543562752810471753132873407430207957054451860827432842101741687599265967856594122551692081845781429960139163353688585052289 (-1541862819008909628625101/393700000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3396100028026798594272319664517458642412904144440036564321696236860435358397443508860764084905740592380376385939557120500325764525584479226387560429869711251406245606834056665867905114224320148679224934948743341974823319648429043588946723679989889 (-307992809257367970339501/78740000000000000000000:ℚ) true))

private theorem packedTree7OK : packedTree7.checkList model ((((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 false true).bisect 0 false false)=true := by
  decide +kernel

private def packedTree8 : ClippedChartTree 614 52 4 :=
  .split 1 false
  (.split 2 false
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 3400565982787082167648333034518344226098297400596187259666238079418172292295868660890177834653187669268934119504597378186362661750282244411945092968827433054163784540521290890478433635959018717718349243676588478414757744717697494516029103767376133 (-1541989175469861417271047/393700000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3399332139647686242883576898830395695469133088022154986543559644372413343544049402824783952601586428184827058406457822911506059733803878772623734262228402232740020218435062595856177427260520739803654369736361558942835581998741075127712912318746886 (-192678710559555608424921/49212500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3400565071144484102190347680583466287116129246660052567739346593927456523957398634485248393950369044696276283333877735617604861976173397415154505092392676831344376777581205283523521742576077030473419642417888970983042639582313597796431057620914437 (-770994357852056333341209/196850000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3386109493074216403162629398193254979077249440914125284908137105337762095493068268782695628016113792127457955373674030821548243964058997743650516817602258395659502278574371441496409465319867264930127534200367629291868981589764712490746410932191361 (-307086769259852582049327/78740000000000000000000:ℚ) true))

private theorem packedTree8OK : packedTree8.checkList model ((((((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 false true).bisect 0 false true).bisect 2 true false).bisect 0 true false)=true := by
  decide +kernel

private def packedTree9 : ClippedChartTree 614 52 4 :=
  .split 1 false
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3399589222860390990110662607882961913669683873805335902424447275426974555170183067660318846150563343668754318523322952962789475387102157864189435885646751417495263186879314676604161851663792682028643467002251034229774818059627904161534521511649410 (-1541546262176833626817989/393700000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3399257541236217915922409028708468715808429478768827083970985397615166371497206802069786496412090723509593396567039629018211713278323425687669945316354902854860279819247249622581761675881274601270150327065263700648028550147840092547872013852745858 (-1541395830007722497266191/393700000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3381827690118777837906164439526427040892797809729475164037085118036687053482649892795923450838817189277540466080436874139018946142555848318822076566701233853262073013858875823207545623888113302294078651739380748589955710861053844900321888255688833 (-1533492266726889416162091/393700000000000000000000:ℚ) true))

private theorem packedTree9OK : packedTree9.checkList model ((((((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 false true).bisect 0 false true).bisect 2 true false).bisect 0 true true)=true := by
  decide +kernel

private def packedTree10 : ClippedChartTree 614 52 4 :=
  .split 0 true packedTree8 packedTree9

private theorem packedTree10OK : packedTree10.checkList model (((((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 false true).bisect 0 false true).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree8OK,packedTree9OK⟩

private def packedTree11 : ClippedChartTree 614 52 4 :=
  .leaf (decodeClippedLeaf 16 3400798842353605777655479316786659210904516713419621041319285971382766987987813783180959023275347256857541685677344869474392168023896732444849050039564309644995506352661991333311048459878896086752235149734749484566194089864616706265025518634619145 (-1542094763943932025893199/393700000000000000000000:ℚ) true)

private theorem packedTree11OK : packedTree11.checkList model (((((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 false true).bisect 0 false true).bisect 2 true true)=true := by
  decide +kernel

private def packedTree12 : ClippedChartTree 614 52 4 :=
  .split 2 true packedTree10 packedTree11

private theorem packedTree12OK : packedTree12.checkList model ((((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 false true).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree10OK,packedTree11OK⟩

private def packedTree13 : ClippedChartTree 614 52 4 :=
  .split 0 false packedTree7 packedTree12

private theorem packedTree13OK : packedTree13.checkList model (((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree7OK,packedTree12OK⟩

private def packedTree14 : ClippedChartTree 614 52 4 :=
  .split 1 false packedTree6 packedTree13

private theorem packedTree14OK : packedTree14.checkList model ((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree6OK,packedTree13OK⟩

private def packedTree15 : ClippedChartTree 614 52 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 3391386132526722741250364111228060228429284763931905958447599407965207500870036965300521676411004041322904358143441523738403758824446366993915452742010420040494010584919576096805727481146185105038466359841342580130938779563512029020424275401199873 (-768913267242677642934369/196850000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3391386132526722741250364111228060228429284763931905958447599407965207500870036965300521676411004041322904358143441523738403758824446366993915452742010420040373069049949665351619163845883153462437917233419231747216061798693590208468397303190343937 (-768913268343813524280249/196850000000000000000000:ℚ) true))

private theorem packedTree15OK : packedTree15.checkList model ((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 2 false true)=true := by
  decide +kernel

private def packedTree16 : ClippedChartTree 614 52 4 :=
  .split 2 false packedTree14 packedTree15

private theorem packedTree16OK : packedTree16.checkList model (((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree14OK,packedTree15OK⟩

private def packedTree17 : ClippedChartTree 614 52 4 :=
  .split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3400736798563061980607682248381091272320340351274066243221661692017921482985959998426954158811774657406774109223447520231734686995823532697402846791517560694381486395824080786480722552356748066929369157476765663659178976175099126761278600397013120 (-154206664783349108515707/39370000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3400736798563061980607682248381091272320340351274066243221661692017921482985959998426954158811774657406774109223447520231734686995823532697402846791517560694290845479637442303432706094483612602299366473775845818353434496457482957052926202289668224 (-1542066650244198091619241/393700000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3382345815677757994428128725341845028477207271495431454876449420085006794202574885960201541383248633010442521339203551725637432814667727202269433814142332252925128928944265040087731048794586097525751172825295636720728176065561659014904092567056512 (-766863605578156925442009/196850000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3382948437482129573913927019769236893329163630350016843746245709274789867752926947496032664751743497413069344369084218844899284891223157017102112933018983038725116744955524592389708311488179478871899959821773295163994532240646781441265248845840512 (-306800096340818995164801/78740000000000000000000:ℚ) true)))

private theorem packedTree17OK : packedTree17.checkList model (((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false true)=true := by
  decide +kernel

private def packedTree18 : ClippedChartTree 614 52 4 :=
  .split 0 false packedTree16 packedTree17

private theorem packedTree18OK : packedTree18.checkList model ((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree16OK,packedTree17OK⟩

private def packedTree19 : ClippedChartTree 614 52 4 :=
  .split 0 false
  (.leaf (decodeClippedLeaf 16 3387665693036352234096800407098830358320496585194685457046757263736125201666852199597433293232603320247069297961490595936745855653296096298439993613156740177918986034905217685634323005457813156180349473547729932081587854298486015587864252942733569 (-1920174369672721373556957/492125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3384571395729388095381069037054089557581030094210704117387858603314941849422724933667989916992008584432877788711097823840955632428627520897629467031862025465731822001594060432203229060070581459736707067009366150366113100061888243080205033542340874 (-47960512559486643725301/12303125000000000000000:ℚ) true))

private theorem packedTree19OK : packedTree19.checkList model ((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree20 : ClippedChartTree 614 52 4 :=
  .split 2 true packedTree18 packedTree19

private theorem packedTree20OK : packedTree20.checkList model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree18OK,packedTree19OK⟩

private def packedTree21 : ClippedChartTree 614 52 4 :=
  .split 2 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3400106905621537834906515718789477844435662964389650942529695657531492505146597542090085994058369420133362698022386865575216538109155373672589222362068524962796816551472915010298350577014684741706857806059731670184197504858738366264426605329686658 (-770890485881132430622611/196850000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3394349882613618837840243896599116255084440350091318505663921041788811523444605134328590108706076827524458660499122767128724668745410019233451119237437092741948910526873940248807800423142965414408091026509941913026250675115616870743762064568955010 (-384792610394827031693187/98425000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3377678596278712702740111460920764535420214683475083887262901242498855534984914752954711736822330209211649956374002230924435299917111367263187331210284840334071465632172056233513159306601705536340267439034630953239177173279694826251993695004835970 (-1531610840524392961583523/393700000000000000000000:ℚ) true))

private theorem packedTree21OK : packedTree21.checkList model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 true true)=true := by
  decide +kernel

private def packedTree22 : ClippedChartTree 614 52 4 :=
  .split 0 true packedTree20 packedTree21

private theorem packedTree22OK : packedTree22.checkList model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree20OK,packedTree21OK⟩

private def packedTree23 : ClippedChartTree 614 52 4 :=
  .split 0 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3400070309682950779148481707751898772080944877204549283380209926481820570926961393125716850136231758545892978370788720055253832435493024938676210863336208714900585112609265581063500300076258890550309683473308508975430684754500224153493798816141583 (-1927205473816233054926913/492125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3389275784099510691017631972313047806135952501952842833408524601073697141130241371598148531703646064601717194268801333660088811344391199740364436214805990866626993812360347305574876238631190200433697403855881529820852753366913099992275173995360527 (-1536869593503412873891287/393700000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3391562313970566436272628209480746006424810758052163601008627929152524777798455209206477898399174211298777409268731040125884409740363093213450523749886927591855984871149555830781941200449354771596691386757080765653151283857385015586256933837783170 (-96119152681886251360869/24606250000000000000000:ℚ) true))

private theorem packedTree23OK : packedTree23.checkList model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree24 : ClippedChartTree 614 52 4 :=
  .split 1 true packedTree22 packedTree23

private theorem packedTree24OK : packedTree24.checkList model (((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 1 false false).bisect 0 true false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree22OK,packedTree23OK⟩

private def packedTree25 : ClippedChartTree 614 52 4 :=
  .leaf (decodeClippedLeaf 16 3378238735538005785344895987864237969310440745242155098446962378310789013094793741672807365460890040295249628276908070505459183601231197569273338015259964290533907251174120477470539429471791380306117309033423934489738510637241867705298025120878869 (-765932430117372905246901/196850000000000000000000:ℚ) true)

private theorem packedTree25OK : packedTree25.checkList model (((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 1 false false).bisect 0 true false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree26 : ClippedChartTree 614 52 4 :=
  .split 2 true packedTree24 packedTree25

private theorem packedTree26OK : packedTree26.checkList model ((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 1 false false).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree24OK,packedTree25OK⟩

private def packedTree27 : ClippedChartTree 614 52 4 :=
  .leaf (decodeClippedLeaf 16 3385338998797111000662629747364476445293943545229062605233046535082247497550425336887620016019268931321878585284460974553643679938343688590559027942479902477945898150266435621683385450674980616099683804215237684909630089385697351836765025484607618 (-1535084476391850467624811/393700000000000000000000:ℚ) true)

private theorem packedTree27OK : packedTree27.checkList model ((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 1 false false).bisect 0 true true)=true := by
  decide +kernel

private def packedTree28 : ClippedChartTree 614 52 4 :=
  .split 0 true packedTree26 packedTree27

private theorem packedTree28OK : packedTree28.checkList model (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 1 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree26OK,packedTree27OK⟩

private def packedTree29 : ClippedChartTree 614 52 4 :=
  .split 2 true
  (.split 1 false
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3399829271379974731048170682952819903752428425367706005096832049966364205677902207845300716806461979932018880394195890863236987374958969049520523041024485224611978862773635206199094102094918174544406016100196087908637567805541400188762209586897026 (-19270688903396967505983/4921250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3387884304931411684716714192882880530362915100796012743336373974183821663003822036927178131468552289339837176072528595083316214914774397486580462704904681365254864031555661638716916286119715271961533038977951697782886651680527206382244897442394241 (-1536238649150165969214801/393700000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3359139458447727467783020678975048132194600836697685379786848698137547108875321387751482177111233730660316351298245358007386149578740806183992257397821649468789878448833853535811577224861453094299848210096303590851850310637641806983797827667841301 (-960722595408024625120161/246062500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3382848052608596616616405913823260283992720165003896937677869909284755939351613042964605754559820947862826696826507624517080971436724487971486062095424970486244407381984587993457472839019826568743029300141297606602310662708605769628812788518965525 (-61358197449741036899631/15748000000000000000000:ℚ) true))

private theorem packedTree29OK : packedTree29.checkList model ((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 1 false true).bisect 0 true false)=true := by
  decide +kernel

private def packedTree30 : ClippedChartTree 614 52 4 :=
  .leaf (decodeClippedLeaf 16 3384943971035825415375427937310406103628890350028463182722365024299950741517860608120590677082709044833518913737869925720622319842112645695680687303522592962649877997252027929342747611258792148515465146675998691091859775732155295611196132239831170 (-767452665047276915266527/196850000000000000000000:ℚ) true)

private theorem packedTree30OK : packedTree30.checkList model ((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 1 false true).bisect 0 true true)=true := by
  decide +kernel

private def packedTree31 : ClippedChartTree 614 52 4 :=
  .split 0 true packedTree29 packedTree30

private theorem packedTree31OK : packedTree31.checkList model (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree29OK,packedTree30OK⟩

private def packedTree32 : ClippedChartTree 614 52 4 :=
  .split 1 false packedTree28 packedTree31

private theorem packedTree32OK : packedTree32.checkList model ((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree28OK,packedTree31OK⟩

private def packedTree33 : ClippedChartTree 614 52 4 :=
  .leaf (decodeClippedLeaf 16 3377010179925679317431372888084862840469355920114113615979120538609027087700582140478706960894720817542818014530422975175807346676637034263475703662045555914926060315232181415933358024036375735586093864046923990385389346470435662388523074002178327 (-1531307766250511932290771/393700000000000000000000:ℚ) true)

private theorem packedTree33OK : packedTree33.checkList model ((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree34 : ClippedChartTree 614 52 4 :=
  .split 1 true packedTree32 packedTree33

private theorem packedTree34OK : packedTree34.checkList model (((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree32OK,packedTree33OK⟩

private def packedTree35 : ClippedChartTree 614 52 4 :=
  .split 2 true
  (.leaf (decodeClippedLeaf 16 3400254539628590329362671688468380152550104095088216349477093591320223031028476729618826359794492703918383847077374308205725232719999687774115956298628334857188108214673735729985717183544692042437936211760269484102657472131432553739874165974454551 (-1541847954738121149320679/393700000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3290578413110229186501916680489264620105649682551627670369538173454106531265019959050169482385349560322604876255682044430765504821772095631455820816454771567580282618405026828454941968803845812036608174239999605409095908699509524278187653597843735 (-1523454962992221896779617/393700000000000000000000:ℚ) true))

private theorem packedTree35OK : packedTree35.checkList model ((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false true).bisect 1 false false)=true := by
  decide +kernel

private def packedTree36 : ClippedChartTree 614 52 4 :=
  .split 1 true
  (.split 0 true
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 3399227743546721125811403465472135103859453967608747623457894675873744573106389445586442510897577412871205099111037374762894418199201465634661142044017710019049219390507352323201123242742443489890909495682856937340522921751396501428649051302744341 (-2466211766815737463341/629920000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3383525923997720753353710737698381457206365069217887046096839491971190373221067261255724900765945519978150749025423577975248560461894288608801546911732669073874411870629085160188870901982961138718152560836917799237490371947622208956423743203791125 (-383565589712178649909269/98425000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3033192561109370900051502047317383555125079971013714467982062589199587709780349802596910454405764137397448060556321967716008063858945448976716521592646479131341192818430108022670269174832874590730402261907452078680826614535974128805321345488326786 (-1921709737486371342289047/492125000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3204818657124343665308869145919124265997526008295620819185855284795673384560107086074634963863211989582752661360614099802432981551985858545626926605535423350389957793509720005519795432394273626049307048075357654410403969356851789402722329489395991 (-3832877053094880712510299/984250000000000000000000:ℚ) true))

private theorem packedTree36OK : packedTree36.checkList model (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false true).bisect 1 false true).bisect 2 true false)=true := by
  decide +kernel

private def packedTree37 : ClippedChartTree 614 52 4 :=
  .split 1 true
  (.leaf (decodeClippedLeaf 16 3124009641385556807088453641412157475299211521632936107114332544991449711662807134588342479663309900269589875223533277884252971207765849505479895749888570025997918504274151108630726880862038936430511995292174461592937333482584752299417181998371095 (-307062159064364093987583/78740000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2757076725411317391002155670744159702913832267818284546405165494487137699370648300926961447177792889802774440877076884081315872215941527494840709118718825358742046998435973904803987653877851754965471757858862351406404796489022706770270330816454786 (-1540837895929388730875541/393700000000000000000000:ℚ) true))

private theorem packedTree37OK : packedTree37.checkList model (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false true).bisect 1 false true).bisect 2 true true)=true := by
  decide +kernel

private def packedTree38 : ClippedChartTree 614 52 4 :=
  .split 2 true packedTree36 packedTree37

private theorem packedTree38OK : packedTree38.checkList model ((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false true).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree36OK,packedTree37OK⟩

private def packedTree39 : ClippedChartTree 614 52 4 :=
  .split 1 false packedTree35 packedTree38

private theorem packedTree39OK : packedTree39.checkList model (((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree35OK,packedTree38OK⟩

private def packedTree40 : ClippedChartTree 614 52 4 :=
  .split 2 false packedTree34 packedTree39

private theorem packedTree40OK : packedTree40.checkList model ((tailRatioRanges (1:ℚ)).bisect 0 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree34OK,packedTree39OK⟩

private def packedTree41 : ClippedChartTree 614 52 4 :=
  .split 2 true
  (.split 0 false
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 3396105680210907400037199334235993917508253292959963263044510305852457490203874326039817994490161583605488108437808541626516338919861033862540626718443389148205937518828887622120349529878886971920065793086920047823802862218224414793442739505774720 (-1539966653675166035552571/393700000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3370363706305049399271286553785773429276278402754883846730599544479984597260390893675594707441503422830093537043255742629884466555429005977515891675830942838245809356851350507968174675885700912471412230676576211611900068569959217479174370469900416 (-1528293919037706365677071/393700000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3395363759417524104391153809508527954315534031383357561769889859183226420955098400588911135662270181917532592221888597096069112139485472238470924958708424160601078969855727814782685639959717216286995372203348431317121215395874939136465516089290882 (-1539630228082000284140319/393700000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3332717868008343072114820090449580420835841487676313114239194872923269104189985989496759832678289761791080115278422330548806721146286396952893359915207601728833370035515103585956563101115083882694761352992264995078278139921958506477568564757983515 (-3778058465216385616937187/984250000000000000000000:ℚ) true))

private theorem packedTree41OK : packedTree41.checkList model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false)=true := by
  decide +kernel

private def packedTree42 : ClippedChartTree 614 52 4 :=
  .leaf (decodeClippedLeaf 16 3349799315371665233740899576664704913807894255056948837730049139593470697661230122618682237998328484899570733450983995517499227414516745798262662221910545975035778513087520610730744420893711074870005698205378590707221719116936095169128910343983387 (-60758759280698196160107/15748000000000000000000:ℚ) true)

private theorem packedTree42OK : packedTree42.checkList model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree43 : ClippedChartTree 614 52 4 :=
  .split 1 true packedTree41 packedTree42

private theorem packedTree43OK : packedTree43.checkList model (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 false false).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree41OK,packedTree42OK⟩

private def packedTree44 : ClippedChartTree 614 52 4 :=
  .leaf (decodeClippedLeaf 16 3260086729173650937913916266284692655216646977409343398750765890333619834193634758891304841762144528336774157612966762594221621130559327899426264984713576347328290929137798202842637858154575646058618672915506998569409762273748799806521476588851485 (-3831513222003853603635603/984250000000000000000000:ℚ) true)

private theorem packedTree44OK : packedTree44.checkList model (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 false false).bisect 0 true true)=true := by
  decide +kernel

private def packedTree45 : ClippedChartTree 614 52 4 :=
  .split 0 true packedTree43 packedTree44

private theorem packedTree45OK : packedTree45.checkList model ((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree43OK,packedTree44OK⟩

private def packedTree46 : ClippedChartTree 614 52 4 :=
  .split 2 true
  (.leaf (decodeClippedLeaf 16 3392047047363519720331478477617083364180499084105562617111591731396411602484562455524653891106624071902863343766422783192841751861174132343047191363752637087728195411535441121762829667760115045277084156371897546284980869330861641867389965609554202 (-1538126254688145426031233/393700000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3011079654058607351220057914117156306570412467058125224588221081684567512888727312991190412882884122667787807599502048981709852153319593267179483769006638985191744215817776041766028947584856302703831587882789014112325426346933998480615508110037274 (-1534062399021465435545967/393700000000000000000000:ℚ) true))

private theorem packedTree46OK : packedTree46.checkList model (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 false true).bisect 0 true false)=true := by
  decide +kernel

private def packedTree47 : ClippedChartTree 614 52 4 :=
  .split 0 false
  (.leaf (decodeClippedLeaf 16 3380010708279680712617671056446377032337883342218553807613705845988804047868976267344884384484467221413223678339833596266426888996303385882601292938703147016907702692243337277072281953066436265278441047821263599323717093442498577136774346269348128 (-153266837713154509449051/39370000000000000000000:ℚ) true))
  (.split 1 true
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 2372069791659717912404754030726973011310341349009523784038729284807427323439381468500590734005679228909416442840493986996335129241580366764379414123997289141072865796718054922049268828289550438409127301957841164920628620971165993692464589367177505 (-3843441799651284177902613/984250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2478237813272305752203162142908353288976602517897495752554048400802273980626609772832718839707035802977118683012459900068148386566198498878570372278540546921741670874257222547565713384654831544300961336805251244215530044917901730560678301176889633 (-7703879481838998384664527/1968500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2055497289112186479218840198694037776151541909662043611223630323702179670761766019204714511545421764007191875311474599075525436645422813389879157167517530643445416248216287452610339694319477744696131447383512017597650659476874207908998656300429604 (-150044568346330847454141/39370000000000000000000:ℚ) true)))

private theorem packedTree47OK : packedTree47.checkList model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 false true).bisect 0 true true).bisect 2 true false)=true := by
  decide +kernel

private def packedTree48 : ClippedChartTree 614 52 4 :=
  .leaf (decodeClippedLeaf 16 2642627108013887332228046344158495287680905726890003841477293417233948703172344122667326941873512742192801956992439677499040806284599382219218601754756901071885079045354053451530263865833652302695782974342004215160106532274193717089441415476891933 (-770788846710531677302449/196850000000000000000000:ℚ) true)

private theorem packedTree48OK : packedTree48.checkList model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 false true).bisect 0 true true).bisect 2 true true)=true := by
  decide +kernel

private def packedTree49 : ClippedChartTree 614 52 4 :=
  .split 2 true packedTree47 packedTree48

private theorem packedTree49OK : packedTree49.checkList model (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 false true).bisect 0 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree47OK,packedTree48OK⟩

private def packedTree50 : ClippedChartTree 614 52 4 :=
  .split 0 true packedTree46 packedTree49

private theorem packedTree50OK : packedTree50.checkList model ((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree46OK,packedTree49OK⟩

private def packedTree51 : ClippedChartTree 614 52 4 :=
  .split 2 false packedTree45 packedTree50

private theorem packedTree51OK : packedTree51.checkList model (((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree45OK,packedTree50OK⟩

private def packedTree52 : ClippedChartTree 614 52 4 :=
  .split 0 false
  (.leaf (decodeClippedLeaf 16 3400499667299792809213193554140567441811603365943091037105356415526543552725511935375407732052983151142815795341894533084627141120486750670496815427314769879439612690140257415771333352390559881467038727493667443117238186284724174307646894753906968 (-7709795706049926238299393/1968500000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3370811583290101263101941102802295666362120735599968735162379233510558718826028242508892905823858105468520039720269797316217257176009449003655231886809857872739687462715883318139538819793061594884495807740290565059160757893567258119564914616066177 (-1910621268815273011547709/492125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2797798576069159988610605540040474468935795962012217072635597170381441982904239949795721729612527938048748753366480767039783702264356317441253080695411555867437144010411140613002241183655918063071870608259089315718329045608212153773238765602218265 (-479770195981333412507247/123031250000000000000000:ℚ) true)))

private theorem packedTree52OK : packedTree52.checkList model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false false)=true := by
  decide +kernel

private def packedTree53 : ClippedChartTree 614 52 4 :=
  .split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3102976718250537990003345781704745363663670209782501043793583664792817935162422705658105914937304341876052256020601865124790834088420741179608776380627521045953612393416595230273756169104081508024765314683475013901588874924499567980982335269113984 (-1541653322274043513981527/393700000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2406147877577794266705789189111720164540692115911936063206824451800748900804828254464713401465693554116262198709214463777065763122464417758145929078393017023856416509557091456532353972765672935987740463994389409657034213211586217152358677682614403 (-7682951004615582835005513/1968500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2957725666808576291248417297443344003984332662595087004244698852579200407758085378804621105667278918685901232394609185729409079814606590679530477516258472245673607213738939725234677798357925798705843905068542038474414448136877700304438043146277150 (-1537950577442168610559569/393700000000000000000000:ℚ) true))

private theorem packedTree53OK : packedTree53.checkList model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false true).bisect 0 true false)=true := by
  decide +kernel

private def packedTree54 : ClippedChartTree 614 52 4 :=
  .split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3030508112267646446125607704028982486900908354862730932635284101633497801920908233470466076374962674311337725515987279054799619294257676404300259273115602900372608927023462552975341155740078654814986217203946857694614621925478586539812775933858089 (-154013425714369739355753/39370000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2060083085803742462146807968871451193172742087768093919976856589270545362560899829273004889522053488750684999973356537688635246873388081106041851731946301443173724139212220274638323710365615819909129121616699879629993408596386622187313499833192746 (-481888097706376853241723/123031250000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2783978673359183300061872907813244106949445212318346773890297964164301276868207021916390939132911163394527862817086833250994956559712752183611132361530694271493371366913818160761513236042267996063773846129576554221685985895956443799489479627591971 (-61678564944709416749283/15748000000000000000000:ℚ) true))

private theorem packedTree54OK : packedTree54.checkList model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false true).bisect 0 true true)=true := by
  decide +kernel

private def packedTree55 : ClippedChartTree 614 52 4 :=
  .split 0 true packedTree53 packedTree54

private theorem packedTree55OK : packedTree55.checkList model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree53OK,packedTree54OK⟩

private def packedTree56 : ClippedChartTree 614 52 4 :=
  .split 2 false packedTree52 packedTree55

private theorem packedTree56OK : packedTree56.checkList model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 1 true false).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree52OK,packedTree55OK⟩

private def packedTree57 : ClippedChartTree 614 52 4 :=
  .split 0 false
  (.leaf (decodeClippedLeaf 16 3300354399489047175986378767116946410043908306513208093349250766761552442737747911848851228493048777781602498286431016696313754884951708946885531817180478560393296831719940001564477794005786940214290447311174709847296235688325724354164082363420960 (-1530615853554275686653657/393700000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3055818905271466112574406429616333694101532673523334852409037462507302696784902818169894916730902684081055986915865772237287819435030072414741416267218261954024924794316713181858582261415575372398587796501761829978838451183612075833197668219777153 (-1920129235858142140518621/492125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1892710219260486143763112501874718420142200219485020880302948258578352278052861830023849493406993753665061660195893770449592299120613395897607556363530510474568498964887997774360526050077032689815358088775675367887115180302664190703154616193630497 (-3845101407150008493790329/984250000000000000000000:ℚ) true)))

private theorem packedTree57OK : packedTree57.checkList model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 1 true false).bisect 0 true true).bisect 2 false false)=true := by
  decide +kernel

private def packedTree58 : ClippedChartTree 614 52 4 :=
  .split 2 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2176291886899541107422760631867638697648017026260139012576727243052858607939110606944725666646666807830865853171408456899807772637989631104519781749440632068020454564015835441958535623954388275933490650943596975210701371964867637780497784060109099 (-7708865633199273740861403/1968500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1527833864800162775572904329051935586560486462462782772095073131823137192693943941902754296732182876378019047382934103384618982991060298966005201388450419538169773490407697099836212309800045168501443534240432013181038362467837470065869968077095212 (-1541397528268859408415921/393700000000000000000000:ℚ) true)))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2569199063313671359397150745065029534457781438762366929404823571229062725093841148372301776692752787570313700625925243938963032709725650077349510821465007126679563228563933744962047832070895359432377775558845199044265044067784114679298789321822507 (-307256932661524275205191/78740000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2037376985937766692414023937538182108365691472857208198903699212762894819861265287065564218451471624744067162517211325822337575020716614977859317828151961820041796759184192079342920130769036096064271788944829557616823833589317467629770920393216301 (-49675854783501343417041/12700000000000000000000:ℚ) true)))

private theorem packedTree58OK : packedTree58.checkList model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 1 true false).bisect 0 true true).bisect 2 false true).bisect 0 true false).bisect 1 true false)=true := by
  decide +kernel

private def packedTree59 : ClippedChartTree 614 52 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 2553694913926901852892514228279497532535998954697334846926465569521650039907922287806520116605805012665776494217836297394776423966231216097407270153179089975148056323291769230256895854630463125471461523854530185417576719360015580889583643658199342 (-7664504566231785786383631/1968500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1898440466022948424678255833477923462229847005033992609059834161124551244292591380346052356545630281226135876050420900310504045938988561577388621446973927911118828070652205650816373358476743105587664409143455775668643611090861892766019468363649326 (-7621477145233964258679171/1968500000000000000000000:ℚ) true))

private theorem packedTree59OK : packedTree59.checkList model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 1 true false).bisect 0 true true).bisect 2 false true).bisect 0 true false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree60 : ClippedChartTree 614 52 4 :=
  .split 1 true packedTree58 packedTree59

private theorem packedTree60OK : packedTree60.checkList model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 1 true false).bisect 0 true true).bisect 2 false true).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree58OK,packedTree59OK⟩

private def packedTree61 : ClippedChartTree 614 52 4 :=
  .leaf (decodeClippedLeaf 16 985460357851372770659463360978994670098761859533575302548281989225965235700896914985438435543763953675643493254056170457741135712339550009516963597676364096811902944533194856294722617151842081380179814450460954304059975897727065472036625960206642 (-480723109461024181169109/123031250000000000000000:ℚ) true)

private theorem packedTree61OK : packedTree61.checkList model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 1 true false).bisect 0 true true).bisect 2 false true).bisect 0 true true)=true := by
  decide +kernel

private def packedTree62 : ClippedChartTree 614 52 4 :=
  .split 0 true packedTree60 packedTree61

private theorem packedTree62OK : packedTree62.checkList model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 1 true false).bisect 0 true true).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree60OK,packedTree61OK⟩

private def packedTree63 : ClippedChartTree 614 52 4 :=
  .split 2 false packedTree57 packedTree62

private theorem packedTree63OK : packedTree63.checkList model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 1 true false).bisect 0 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree57OK,packedTree62OK⟩

private def packedTree64 : ClippedChartTree 614 52 4 :=
  .split 0 true packedTree56 packedTree63

private theorem packedTree64OK : packedTree64.checkList model (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree56OK,packedTree63OK⟩

private def packedTree65 : ClippedChartTree 614 52 4 :=
  .split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3180581779101256992979322674679660425317126604647527716208237456400943916486822591664705452999952339128914282835648600151870747489623675392714200352281045679662984265718562955017089989914869003496103068100798491644295165143266908510831833931927834 (-1521581488170543016410183/393700000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3096445866958296470201620846624910914732474368592498119129810876940239662972873493748037121878877053399191712195277350971626698653190311056778007684899829404233858741080215016317272066332619218498621468518250251486239857527668950535418169440948517 (-1524830890821492331937121/393700000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1341742344974861427716832328781693251453828934736692849368053180347295781967599211130759230885184117429879062014296766894468824708171028166755005830236487790166023216889442243830065758969864647783224553389556109135445759239910144591591015285739801 (-3832497845624329279100049/984250000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 2068313134711386974335519871352894022813958804211321762270735270433306615726125322890909461613887688143453170062198855158502144368279425589965804922478800206816933319045127661379011489242107663692150649576781208633658318438550724562854581546213506 (-305958721626587957608791/78740000000000000000000:ℚ) true))

private theorem packedTree65OK : packedTree65.checkList model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 1 true true).bisect 0 true false)=true := by
  decide +kernel

private def packedTree66 : ClippedChartTree 614 52 4 :=
  .split 2 false
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 2770545541533244528447098037286100314619657313504160891706159039335600403734385175299051065264202490376484347666186640669385777761136308076673494460354018514746310373285729441873448538650224159925994426318329573604035382090432886080799146970272029 (-1542045178767950437325439/393700000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2425136845913684767475349396917149854820837990469713355167763926733034626891992257596432695263781522929988586922561552891571616252128999506734388789724701693189813117697455753086946274497635651376873236035809872679100860397944887624691014454300957 (-7598649347712568269066891/1968500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2052972924710713957610346688643722016261758238867028492812888369976808225991965251578954557402279266459219768393443141742927459478927045310443369470504149982473170238918312818376770463901952424958204868078727340408916871476829765960029657606213917 (-304109507756487917419821/78740000000000000000000:ℚ) true))

private theorem packedTree66OK : packedTree66.checkList model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 1 true true).bisect 0 true true)=true := by
  decide +kernel

private def packedTree67 : ClippedChartTree 614 52 4 :=
  .split 0 true packedTree65 packedTree66

private theorem packedTree67OK : packedTree67.checkList model (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 1 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree65OK,packedTree66OK⟩

private def packedTree68 : ClippedChartTree 614 52 4 :=
  .split 1 true packedTree64 packedTree67

private theorem packedTree68OK : packedTree68.checkList model ((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree64OK,packedTree67OK⟩

private def packedTree69 : ClippedChartTree 614 52 4 :=
  .split 0 true
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 2444401052173450723197889409513698405373226774757511906249563212399720383427859422775174730138617144121223135249946728335796447168299582911635221761264375256495531231056832627105180996697078390746277131764876973026778014205947650000568410041831707 (-769621107594139696470411/196850000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2171985495640880985096884238905781980108842220951721481858602307152082546034106955040967405201477779854388108655515311127964359031100340974318938989876877033206777344078250824962393138397263836164257443810142681769401842159036183569525386718769282 (-379110867115324701282489/98425000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1888646116557508746747728588278816250407889811775074794183899472004140914010976021033510206819340882675624631432108344130094316517791615452203865693348095217382544634799826022554458599632327863150723271374865801887798741767441111253823365032005917 (-1527704191926996308488449/393700000000000000000000:ℚ) true))

private theorem packedTree69OK : packedTree69.checkList model ((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 2 true true)=true := by
  decide +kernel

private def packedTree70 : ClippedChartTree 614 52 4 :=
  .split 2 true packedTree68 packedTree69

private theorem packedTree70OK : packedTree70.checkList model (((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree68OK,packedTree69OK⟩

private def packedTree71 : ClippedChartTree 614 52 4 :=
  .split 1 false packedTree51 packedTree70

private theorem packedTree71OK : packedTree71.checkList model ((tailRatioRanges (1:ℚ)).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree51OK,packedTree70OK⟩

private def packedTree72 : ClippedChartTree 614 52 4 :=
  .split 0 false packedTree40 packedTree71

private theorem packedTree72OK : packedTree72.checkList model (tailRatioRanges (1:ℚ))=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree40OK,packedTree71OK⟩

private theorem tree_checked : tree.check model (tailRatioRanges (1:ℚ))=true := by
  rw [show tree=packedTree72 from rfl]
  apply ClippedChartTree.check_of_checkList
  exact packedTree72OK

private theorem numeric310Positive0TailsG1S3Grouped4Support16Direct (p : ℝ) (hL : (127/40 : ℝ)≤p) (hU : p≤(16/5 : ℝ)) (X : Matrix3)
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




private theorem physical310Positive0TailsG1S3Grouped4Support16Direct (p K : ℝ) (hL : (127/40 : ℝ)≤p) (hU : p≤(16/5 : ℝ)) (X : Matrix3)
    (ordered : OrderedChart p (model.core.parameters.k:ℝ) (model.core.parameters.A:ℝ)
      (model.core.parameters.d:ℝ) X model.core.orders model.core.signs)
    (failure : tripleDeficit p K X<0) (cut : SmallRowCutAt p K)
    (hEscape : (1/4 : ℝ)*pair X 1 1≤pair X 1 0) : False := by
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
  apply numeric310Positive0TailsG1S3Grouped4Support16Direct p hL hU X chart mainPos ?_ (RatioRanges.start_contains chart)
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

theorem solution (p K : ℝ) (hL : (127/40 : ℝ)≤p) (hU : p≤(16/5 : ℝ)) (X : Matrix3)
    (ordered : OrderedChart p ((453871553/393700000:ℚ):ℝ) ((4607388153/1968500000:ℚ):ℝ)
      ((877/1250:ℚ):ℝ) X ![![0,1,2],![1,0,2],![2,0,1]] (fun _ _ => true))
    (failure : tripleDeficit p K X<0) (cut : SmallRowCutAt p K)
    (hEscape : (1/4 : ℝ)*pair X 1 1≤pair X 1 0) : False :=
  HlawkaSchatten.MiddlePrimal.physical310Positive0TailsG1S3Grouped4Support16Direct p K hL hU X ordered failure cut hEscape

#print axioms solution
