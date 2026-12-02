-- Prove2me | solution 1 for Hlawka310.positive_310_noncyclic_tail_0_part_1
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-12-01T16:06:59.990196+00:00
-- url     : https://prove2.me/submissions/090c3ce3-2a9a-4b3d-a9b6-d63412b8fd8e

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

private def supportWords : Array ℕ := #[846733758642802607298548034000882396491982532987990485565520805906153104854286929533874841678998698440714536455398271921661472705504592340220939772849604211339707464709927875988296638700160070855038773976308284549553753103141477039983206839287909895224594080344773844470000976054421283695087035578285649347767195291199519064019086116116038132857347055335183400163398189151741742464102821186260121127406927047534480,
  1017549475999704010106352875696467624745927240109057315260439719733749219647282468553050118156008551066706570592465652209603679442547843591726704491786169682672734364331286763301444705233239408846907096114115690374768948718579193616461416817971743625569800548100917400603831876080627398694864336326263489525028867603972631225526064767353422898856486618510204251591529253263276337517577174106608412848614625232282747,
  986950158202156625829478600122940010213634290928346229346783803230961537336130317732267062786671711565114661504477314041290055354774695303046303683101875684322703618457905495605016217327580250657513692404374353703848854136493916244091613144274348444593638011307752063528012263035292614085623590829592923591773455503375866281681620513363928187513915309844080104498913442148317250391301386165962382246824484920427815,
  861040281220417460284727898385796303211349372411460423372545875347985751502530677225499113121464529295975139348779353002857216129907176532476123389577622925464855570044449730854530163762133305856419787224283261413425031090915625508877705048847155632499067637590657464272580855849596083791223088080364851680014030807059063433951805721397821061297217447719717229644110991097096748235659690301871568700892097426497630,
  1001581691708762442528172173272403383924128842103812632064565687470799895964577631148340725758088592345724687993502393730280048655495275863318575704936814050067002669011118560738214232511022221405130778503087704101341790879545747588326229990020225760645701454701793046711198693031290968179847046877432310744483819758220733073180885160960006164273517716643980767486928856795611346921400037075866976871389018993231202,
  978051839246733950007746669301636414075902772109451168411771961411783829636984503404176057434005936304772048301164225135698952362147815847597651620270480138325798376912834022174521067537079052801986340823362827163270743635149959333178253073869165496698893112087068033201746726315540577998543428602440008862723188394669207878468620567132064430936288511805370232513913606838585296184819321866903353860291130686934092,
  989505746939745332936549963489806940313971738878128332832336467152170614723713702052654076704930699990445935147532845467557367162016362876157140044384034491424754303326017593944077492457448039988829580421438204402925588864975495300499666606674778470265898118748213008257291505327922933380375577746824506389896824666447677880995241090240833101118943905398009669670876496838988034481739877700486277833390498178206438,
  1046563542806983845460465084570941410569919238384020480801987866585238182768660463566023547300664497282665301821939268250403368658405605275020532713687100305537814275061091714927179885992052188181498968400235709805987322708305381951337237498046141083821512185860719186613855735848506346181577672204861342038214510879017663885924647008820012358234783087547760645033256341498064571850917309572886377109275808742675095,
  955427492263212020281426957260659119717002007318112639501172669711059258311000415975451184335121059818021652575098015627920350111035230585925933311455290363580442148728263135378817252995363468010556537976022122648573810422986395506099025695739448338364803548626014955842136318158426373890481113059386751314679111045251858196072343871875736193752540212131498836457250502476606109696623558232719510100408760420861386,
  902051928917972640685886398139529559524747413928735541793326619366432603839968195807158925719726844250619498761828968960412866897789164614674901164783274334247880729528029437839319965298041490192339145380339241704111312375744707510363147080482223309138559254646927353315280105469422128053213126575044624456220230577002796999012899063120123850526885750968182407673116830946163251371893911179047457234273643503557840,
  485956589572895809185477593264337520614796795620794337106622300774880845477684726758168732403349088871312544652429331882871446571326230562583894032609718447315848976556562522923296033799314381594796711283092890715490736668435800636101433921452588614278759297957745764041067207830425370221691437846369497704226244967355685339558922952656989452616314781456786354252889780479442275266134399845004536493504226348937993,
  525443799161126449875191395743591491253977957372851539408146417927538797369685386874059340700120285624418141277696561379230640104986964524129379182551197780124091547288051474782214848814021632149122297297099099442948299485998599475420791902675543020812054536619853284162724973788516788881589457802763414037860438965977359944208817431315368512281551822905128091494910356257124587999288649813007876746206171635179920,
  780878181999078736071614191893736757164735159968098618213473262238214273166139193640456715324348420691300003286777819705610295076796585952300288910743325167899400437266639390918812782880289779214081099718608281158806378951627170120610915530447565182053228822124140065297951160540452661088427436713646753119316346932163809208522017043433228198938742006479173880424294145712181838789395213212314178645972822630820999,
  883748872953105742516444404315694664088478631890320826705550220000487266176692994745462809547196888220311345062879976558967662768871807041413691449717052114212932452869524766167987479864079886954066296306544387199358388737703784523394324669354560402322414535113665204057854058303391120930921326634943638487207169217431179681975374010073078429042354010878603645872026912995842354178292192466091350747023834725568120,
  492925695049916456725955755699857783009333840433922636506182067186408691216862120071618514139230104677446240639596027157995542776074944844647649930938293618363742448570868237612222291491239450903549964398980971037970240758370403298748909943173231358944001247237202423516148025070782451004610854135287167542733818933793318345040511797435619633202826166398815141627853194390954942597917004778210114456960532091428433,
  936343312909210543653514416681226147981540908406317339111410265128922704630326552366677732317500410152624261642255916334628059239429117438940180660413583812451031290858482844312392581483046985335449965293499684751367816422816997006197911519180463153680207757274886813069239081933789665897239977330640442491423050981585091345380270214598418124334408005238901099641121102933219337181949719111165442316076536758056039,
  844968202068103214679510514451022697227279164591773340042251425493637553223796675062526798194555121378347868648417314540494980307917017879652828937736992305667548090677653913654871734976523836117141949672314455647621353427600431920054921604667021253600029660716350388278735585172534060115751760581232829827614340541052225231525411095624925915776575217326507428893406140391594201788363787375664363308258190860349588,
  807936868093570454706023620089925216861395858606369382454848426291341168787792010313498638396446665021383013123722471863998465704608427464558868259824461440856293551791280064486296151324084935930584449133720945259937497551498866477563707608702243112739320479641711054131588911091668669900356855728381554766696182807623944784762347110334631149741941433195271135158609402715029198601640224647271034873424887917522251,
  945103291614563114135698350109717312137137818258727079440045973171125042586776887998799032579328275961535112897297731155097220386412513450889916783943669145940467388670667539929213987692876144546428316618920519188960740384762302825716137107915023921343851078856313226220684505995637354872764524192132168113279983165207966757280768423805370584510195066158164876886311699067106549473000373221238509589132497493624937,
  554076645076643353780384729495890099917548369572179315449069561578672198022015215286689875466074334666315300808593299866946788691770737911598599739132773818341562673414469494771158107322440715676815557161194311013025594439333246452554273102946857332761641809830172830908090078193582912641367872107620114352531098882538806483711142462875651808050911086720756626364320195857248107646056015927465946304295080059171030,
  548540104250983089516004849593129865475036862355067987798806276871343955188761000885497577821822790029560173662449174072697894105447104063371919480635630429188743754391813765963927677528839783787258798943348531929039047138602232612576861603826604300430161432950125381647712426779366485661315751861913257289263812170251637574866887364835961655068110920351402653134888219567214507326092270344100198127613210208358324,
  957775537922612406889943961578900744691913855782389031025064647878203496136935771504902545594279569184794512162345426720858272488221573318966445455541758539382890560252387765686506269459048788793046920272904155769860609611324467545074174738823497626548737644077597976195207285313213827858111525966304560751965529988734473147299860621982470802546020945091977069614181623109417039404352581550381518115862376527499450,
  715248958636588535244890825032204494558199254906526973935713071925597433540824038698077178047670343494741043405365996762514724250446396061872886310838262428363360037231488103638924302756094170709943490455898261404441256619970292059883825472612642577422162883336441375180689419391387288518901796257389846466688035243352757608257895045990446248716958852432122126862606569271082305801729721860089829538092996078792724,
  614102446514417834182168336404783548861773872124073744895678748923045664959139719202022084378193834371998023148466822671566387253507515012519049298323295776479108457715149572317437850440791885344288606029621464585716242497473076062220787386406315477968262257120691397981091010660258126309094278474170290154225135760986823083249549830778181254182872380099252366774483170795374715372149737067007596423047196318171084,
  572443037244041055670314928097727188986337568044491380483312265309810111405807582048779284835726888072450938890029795286891586382629710341316685242930459885418516626490510328646807439465389536558309014570539893418562017435193454818670501642186029763941888332372179035971967573375296158776420546269912459066736404326935985571308730628575972720666901214324679026605972793801878223049868569160759827816660771279260276,
  693414347835539812992137691032560623426992208221583942634928657671113750377509587033632613152679598454524562362538793849942869647926981958790863219637928483207821140566248010621619986255892530837497032737685928534596654409338319385214036858408683524290032371384626494528276359392172868933647094565384734230093665110679444507625696157530074458671445581068635859632456414695930801137574827449642692620616344856432117,
  1136089436797937658563927768232424274679204937092273272766862161073615945056919118017041514713472793078704093328955683406396020311689526011391280302043109159393432246565409517004314385639688763581966605887690991262863123657947812874219425037492512364513051100598500977735216608257474683330516656940743866216363315113245929322719134410615027020349366344444855018671555717140707546901240603628047761929617447987881486,
  1136789504903049794985725917196312799719040009906683229345822137295965982873913422572202952224673488759559802166833431748801434964968755173285184660961485573081464417039460293119987351074359365737599908789656558306942070455685119961163518565769557587062826793376530988236836483876949006756836283384853484835137357819020270797353179979319717569197916743017905287873842619597690410251099515040869842861734394359637480,
  634357749059571878497140871279299812584954381923893549157296628230640024636026938533486553895885757473925939753411636699073740835999409190113846056922640796527733801301818536600367541777487763457023641345727797590301930934594915570819317605750636277281987929851022808234350016503886368700894309249383914525296297218317100664257653164860944522550895943078609317248147120167080951528443230898016135663095541622714679,
  665701940829255281360503117457292682679596571112134369068965004927346886597466167085063433348624238936893428337944462606502681605431786386186124593637954692582558532682490810474095819520746334093145574035901541512989109569560168663151858141247155283060519771394193111810448048237527602814820800707294427450970011714897357079061881659266843055144400354747537490091876285240417491319681596037861975196092689978850205,
  1067535097453113993813040695098481337973465989386407723162749539960561927238444386064004335355343562525686778462697121820062291726015119864041654239242386330059713071310870804843742355021800677491193510904659740999052913556755229828227939321365667952337457546753543766649727928964114705267469227019569908776506163911891836872270778003752461849552008822346676730897301092146732201706291104722406169681712156771533329,
  693239373386327999195425367902780208145094280064759509185315907890628799287932740835609979908438297190772462143009860459861037256692371052831061761317703336076734077211906514043717340546206729554047615173056394246972097458027891453380275768711416272790122131633552696956230241049350323899182508814011403627207066564038116971558784212187764200772853717729550286833795046090914573320680651023693260149301543818757777,
  755307814530602002110882326812486190772661832024951234509143230781790431299710264527514213019477308432070432683105345332351696932608443804286480193736606163408158636224606782805475699937135059021952512291809357259504541809926714160229976418832899254358696911673113493288532373582667725681734575645395671611825434158904605158072857514462326550691133157075509820556753757788630716770149424183555539525519112429891805,
  1081680450566684384921933164956518511642713093557104929361876530905275936476946534359670304844847389565975958253598391015956949732143689458570762370890140897733803127655760451899997913014568417923715556463478143497604433221354173270061509288528876552222993674138772931395760884707950836003255616972587162085897452312261407762279604370359922940609774501896657895441226479075881925565384119984251937601836927540304392,
  1119544675357187246321904232669058629730986628752120563554883567474068002848436153682284778323902605728674683354075624605768420145658630133210514722155426716614145786158793114803882285972176901916652567573292263619383964860285815817418541796235355804668656714140610336892473282144363014326964656554002410840304723193258672304142281967205162478350122936291461045291601608943074666885126287372535229082614273812858480,
  1110288272581787849820051950826424081312463241119819075291571501684870560290496967095614855021719359390117790797641223844528099037521272208240030934812311891851977194011254327672104599194683696425834534379997101222146477327231252590404305432645647627678305613522530784048870574681518546452248498662637091361924739862244125922020423996857872185063757125423665955844569880970259741010856990155734065567336137728127516,
  613452603046623500379084136377990571618011507919373106790970258820207922998397189928978960090924871415235521005080532213484952822743317920946171848311419128795139302176382601141784139526703361319213446296461365011546114629804722418925711828072297225692340088462260138572409984982187752102804757769435686691823950915723957848308332661848463462549391578353423904175238736058608257522808670397543206215380301169914203,
  801672027912609389671068093367260693107840540093926569071633641021579032220263099523097055910856878845782024810861088063555250748110451054337831280296476242642663408030989072674150922129843899146352386317252279274647591622634343802605805177645961485366555364178425640039873861896270146658103851022175017901772617136052082908202556481262668851086913068073786882885928149264005470175383982377905034386397915233440420,
  801185251854307008255593134930623693818015212897295998242067047241801461749694106523838246758485828693641719051958597790278255472787365610211978870996931131387630373857071305873816301689363921509127335185573084500406535745783562958215534388934226098684990587561321521027397909227939234426328587731617952051536668731114106902300309155576235029995212582605801940027826725090381546742833254462105244922268811644404134,
  629489539491604290637402696722493817019598216780154264766493461080059839995350933125696916414600244697048649370225306232827887184842814296298377838019023196365101135544972068371423648128315482700553687530081925169232537467324776897603291432350276752641331176049092964697757724445806373477975347725466345879108776696471658217969442487712999948558366125807732115976346595234354001742727169793755529264394838757586732,
  630207038254616021860781714309714704649989307722610023133554137137622924165940920695317664717918583034094299093514850871014915082493256587764255437455307110402428671640674224518978085065348905169231667040489464499686107730376043403971785751966293600298106676892533030670189830189545124930452346746402347184557361353914340067466173619388286779136248056085420355455800490382649604856591239540302614294054380100250159,
  681192409129440281206528548123159081471135505224196903968114582249627729153123914716283994385955230869992215954132969185312060248983109980362841098196245376027108187443971153619693315317298071486946949829919293230112407028232143550365714060683672882056386979568675082638356561374713494946363116004777030176398696543416944099931979547411486748928188898670401701898655606151928325044743413416401386597216085662687575,
  1063742381793266686560050830626275470318745295927162121498210546332615634119147898496263186937162309834059781856944439410757694989739258505152437553433765992732548421675695643214047391289415933415891348815751723415989871612448627726623580104720486957118517560672829612506507099305788083570475088159270438902518457262726927435836870099686452608413066164396875871781206625919254642905572142090147882595089796275703395,
  730217416552200375760169156750657433602440302853598608764751512043331996992709379707368578930612343567318926114265224388296948897861533084773671027673040601267877059295021090592070635682679520384612433403940148090983979482351909315049148728100099253493148359725256194909409151100778224059047465841156442466612561060554161989161435745571235059125923845432098768517067744745326570984273118969339449929943934775293950,
  801351096616260908807952472802423998035320918446294464674406697810056494924391246301437703553069526562415878097578702188255649795182062946129492626197091701396971291043142568216781753929182592519564156903521740836112490639773039947212808580552096557880229983094048771893375781041453212897240945569687848785995292399732623928973630715263169901997745761439762732757269118178610570881104913227064212524006975811691063,
  2760816532507974103349045006195715292735657574610100472056213645170478335267651561254723720657089840035855816689971647452438646825086827059220811225925413622137282222768552664210801306278229546988730318511444045718477255678826031175480857917431184265437720135]

private def model : ClippedChartReplay 128 730 49 4 where
  core := ⟨⟨(3522239/3100000:ℚ),(36981639/15500000:ℚ),(877/1250:ℚ),(2483305489017/10000000000000:ℚ),(432366728627/2500000000000:ℚ)⟩,![![0,1,2],![1,0,2],![2,0,1]],(fun _ _ => true),
    (fun j => decodeChartSupport supportGrid310SharedP63D20N128 (by decide) (63/43:ℚ) supportWords[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(5232295683/312500000000:ℚ),(10372710013/625000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(150529471/39062500000:ℚ),(300751241/78125000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(150529471/39062500000:ℚ),(300751241/78125000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(9967775520681/10000000000000:ℚ),(4630177799/156250000000:ℚ),(300751241/78125000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(5232295683/312500000000:ℚ),(2387203563/625000000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(9935908720341/10000000000000:ℚ),(17227055683/312500000000:ℚ),(300751241/78125000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(9967775520681/10000000000000:ℚ),(4630177799/156250000000:ℚ),(10372710013/625000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9935908720341/10000000000000:ℚ),(18501904831/625000000000:ℚ),(18358216463/625000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(10083349205517/10000000000000:ℚ),(0:ℚ),(0:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(2432589437599/2500000000000:ℚ),(311500615069/2500000000000:ℚ),(10372710013/625000000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(9967850746141/10000000000000:ℚ),(18501904831/625000000000:ℚ),(2387203563/625000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(5232295683/312500000000:ℚ),(10372710013/625000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(4741950608111/5000000000000:ℚ),(557957149243/2500000000000:ℚ),(10372710013/625000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(2432589437599/2500000000000:ℚ),(311500615069/2500000000000:ℚ),(164719107139/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(353358980533/5000000000000:ℚ),(38898437669/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(4741950608111/5000000000000:ℚ),(154454106343/1250000000000:ℚ),(290539776609/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(154454106343/1250000000000:ℚ),(-22555900717/250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(353358980533/5000000000000:ℚ),(164719107139/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(2670699298703/2500000000000:ℚ),(0:ℚ),(0:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(353358980533/5000000000000:ℚ),(164719107139/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(4375502123203/5000000000000:ℚ),(100147170883/312500000000:ℚ),(164719107139/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(7168228923341/10000000000000:ℚ),(1328769141419/2500000000000:ℚ),(283095044707/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8223412472051/10000000000000:ℚ),(2129946508483/5000000000000:ℚ),(164719107139/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8433046008837/10000000000000:ℚ),(202512974009/500000000000:ℚ),(44924289177/1000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(7152821986099/10000000000000:ℚ),(202512974009/500000000000:ℚ),(1504845468623/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(7152821986099/10000000000000:ℚ),(202512974009/500000000000:ℚ),(1504845468623/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(784980995119/1000000000000:ℚ),(754834197493/2500000000000:ℚ),(330829712159/1250000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(6121899295891/10000000000000:ℚ),(1270295542597/2500000000000:ℚ),(1504845468623/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(8248840317793/10000000000000:ℚ),(529308146403/1250000000000:ℚ),(13092257399/1250000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(5758846055917/10000000000000:ℚ),(181477770323/312500000000:ℚ),(330829712159/1250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(4255351899781/5000000000000:ℚ),(99438365127/312500000000:ℚ),(290539776609/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(361493545117/500000000000:ℚ),(1270295542597/2500000000000:ℚ),(198436931087/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(758237011043/1000000000000:ℚ),(202512974009/500000000000:ℚ),(268824336073/1250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(3/4:ℚ),(1:ℚ)⟩,⟨(5758846055917/10000000000000:ℚ),(45851391617/100000000000:ℚ),(967196796477/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(8223412472051/10000000000000:ℚ),(2129946508483/5000000000000:ℚ),(38898437669/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(3992242527991/5000000000000:ℚ),(529308146403/1250000000000:ℚ),(290539776609/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(2065198398137/2500000000000:ℚ),(202512974009/500000000000:ℚ),(198436931087/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8890033755119/10000000000000:ℚ),(754834197493/2500000000000:ℚ),(283095044707/5000000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(7402123318629/10000000000000:ℚ),(1270295542597/2500000000000:ℚ),(44924289177/1000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(4375502123203/5000000000000:ℚ),(100147170883/312500000000:ℚ),(38898437669/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(7168228923341/10000000000000:ℚ),(1328769141419/2500000000000:ℚ),(33227991621/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(7196402830633/10000000000000:ℚ),(330431416149/625000000000:ℚ),(13092257399/1250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(4336697346827/5000000000000:ℚ),(754834197493/2500000000000:ℚ),(124933526543/1250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(175360311691/200000000000:ℚ),(99438365127/312500000000:ℚ),(33227991621/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(1394544058469/2000000000000:ℚ),(330431416149/625000000000:ℚ),(124933526543/1250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(784980995119/1000000000000:ℚ),(754834197493/2500000000000:ℚ),(330829712159/1250000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(3151712957939/5000000000000:ℚ),(1270295542597/2500000000000:ℚ),(330829712159/1250000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(704749042891/1000000000000:ℚ),(45851391617/100000000000:ℚ),(268824336073/1250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(8223412472051/10000000000000:ℚ),(2129946508483/5000000000000:ℚ),(432366728627/2500000000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(32847516221/2500000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(941290787/625000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(941290787/625000000000:ℚ),(941290787/625000000000:ℚ)⟩,⟨(941290787/625000000000:ℚ),(941290787/625000000000:ℚ)⟩,⟨(941290787/625000000000:ℚ),(941290787/625000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(941290787/625000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(941290787/625000000000:ℚ),(941290787/625000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(941290787/625000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(941290787/625000000000:ℚ),(941290787/625000000000:ℚ)⟩,⟨(941290787/625000000000:ℚ),(941290787/625000000000:ℚ)⟩,⟨(941290787/625000000000:ℚ),(941290787/625000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(941290787/625000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(941290787/625000000000:ℚ),(941290787/625000000000:ℚ)⟩,⟨(941290787/625000000000:ℚ),(941290787/625000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(941290787/625000000000:ℚ)⟩],![⟨(941290787/625000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(941290787/625000000000:ℚ),(941290787/625000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(32847516221/2500000000000:ℚ)⟩],![⟨(941290787/625000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(941290787/625000000000:ℚ),(941290787/625000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(32847516221/2500000000000:ℚ)⟩],![⟨(941290787/625000000000:ℚ),(941290787/625000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(941290787/625000000000:ℚ)⟩,⟨(941290787/625000000000:ℚ),(941290787/625000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(32847516221/2500000000000:ℚ)⟩],![⟨(32847516221/2500000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(32847516221/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(32847516221/2500000000000:ℚ)⟩],![⟨(941290787/625000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(941290787/625000000000:ℚ),(941290787/625000000000:ℚ)⟩,⟨(941290787/625000000000:ℚ),(941290787/625000000000:ℚ)⟩,⟨(941290787/625000000000:ℚ),(941290787/625000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(941290787/625000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(32847516221/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩],![⟨(32847516221/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(32847516221/2500000000000:ℚ)⟩],![⟨(32847516221/2500000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(32847516221/2500000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩],![⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(573127527003/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩],![⟨(2034868985073/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩],![⟨(573127527003/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩],![⟨(573127527003/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩],![⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(2034868985073/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(2034868985073/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(2034868985073/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(573127527003/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(32847516221/2500000000000:ℚ)⟩],![⟨(2034868985073/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(2034868985073/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(573127527003/5000000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩],![⟨(2034868985073/5000000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩],![⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(2034868985073/5000000000000:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(2034868985073/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(2034868985073/5000000000000:ℚ)⟩],![⟨(2034868985073/5000000000000:ℚ),(2034868985073/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(2034868985073/5000000000000:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(2034868985073/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(573127527003/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(32847516221/2500000000000:ℚ)⟩],![⟨(573127527003/5000000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩],![⟨(573127527003/5000000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩],![⟨(573127527003/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩],![⟨(2034868985073/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩],![⟨(573127527003/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(32847516221/2500000000000:ℚ)⟩],![⟨(2034868985073/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(32847516221/2500000000000:ℚ)⟩],![⟨(2034868985073/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(32847516221/2500000000000:ℚ)⟩],![⟨(573127527003/5000000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩],![⟨(573127527003/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(32847516221/2500000000000:ℚ)⟩],![⟨(2034868985073/5000000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩],![⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(2034868985073/5000000000000:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(2034868985073/5000000000000:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(2034868985073/5000000000000:ℚ)⟩],![⟨(2034868985073/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(2034868985073/5000000000000:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(2034868985073/5000000000000:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(2034868985073/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(2034868985073/5000000000000:ℚ)⟩],![⟨(2034868985073/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(2034868985073/5000000000000:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(2034868985073/5000000000000:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(2034868985073/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(2034868985073/5000000000000:ℚ)⟩],![⟨(573127527003/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩]]
  bank := ![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(1/4:ℚ),(-1:ℚ),(0:ℚ),(1/4:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)]

private def tree : ClippedChartTree 730 49 4 :=
  .split 1 false
  (.split 2 false
  (.split 0 true
  (.split 0 false
  (.split 1 true
  (.split 2 true
  (.split 0 true
  (.split 1 true
  (.split 2 false
  (.split 1 false
  (.split 0 false
  (.split 2 true
  (.split 1 true
  (.split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3311789992147573212345316566071371253021826355552281756441399711664473783309009347474813287938429377515375381569513066319769230660104072014722338948820725703943014061893410765357586321966835683534388477362772056376035409310943176463823224271556864 (-29561685030935964962343/7750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3313919380881623528508477231691091510344566784404896044824103970373326327179971479807619875717950080350641144096353269243461772302292018313060593894887218088320287558498782113728115247006418276417902620487163402921453242129647550525004631989833984 (-29580692927066928074409/7750000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3314126532126875759066208692477859130899115489699651834247756923542812049947576631102817007750495649588188357020583891653917786725888273016994539526482875532505528780163999959726750148954466509665711312657063095820414530563526614516720972297949440 (-59165083685806657307073/15500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3314036097181130452600249314773701561130314196073229663017234230474820798072024068508243229208394867931890080691249030623703395025215771937648360145890229414025461622885401065838199908400872366974471487497905151268062819928108643211419935463461120 (-59163469521844116480069/15500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3310666509856427033736948708491189008725098363079283800963528615057947308656203586303367296794079725620152211357336698409966597105867736203437812308396993826605259939568338311518319693873024076143363409722386765650857172946489233446793721196073216 (-2955165715856034099501/775000000000000000000:ℚ) true)))
  (.split 2 true
  (.split 1 true
  (.split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3311989693970451887666798948187336912313742041091130638650980023676050475179498961595909132195213425014653298884998467268436937479967520773000966042034370974205490123252627980229049287436291050070070536166743992556901398135296887031600076204998784 (-7390867027991174380569/1937500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3313875413661456750634196199774630296857837405262591534679169726671271622228135376884453964870032794311076615216373540246524030486245570809272331224181486727871669161912498621626602324257252887540898467623639550118319303488820627965085065317318784 (-59160601004587798238079/15500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3314007185087299957148431741081358506049274342729500274982310511856979472921350802576950913876278219633060502518493646208695080975446692348670867413822737445724856770142766364139414027487874447008835152492727396289488426341526289994774003807727744 (-59162952224271332668419/15500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3314008643715457655603894035006132927753814342151299202518838240229956270036957698898692429411775401386795625108874221904312016780454599499706431873694192637204778489556350304187900091370678033679226596271753745756372379266528110445165487135719552 (-29581489657516558742637/7750000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3306710788434915813306938282701270102587620128463164234495307011053380722879479380275067539561637894584185870238924890499816503891402216684842455168199170320522300143599336225470455816997274680324799545877759892453230921093281567319911797520949376 (-14758173802382998779099/3875000000000000000000:ℚ) true))))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3313201892109872802989413689809817363105232167828567922899756816427411178685277392833410357312826749237351049460748150627083228642114342645028537612170300720900133431050041519560630231689166518941195722192247799103813416161476008783503287265022208 (-59148577568370693391029/15500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3313209549907698375433745883277914824785797690316800397484228823013754064357478971638140426921328319953125473776639264857722709966779344736972774583741571497414214073980456954595483289798441994675907934113430487937511779633465302297376709560258825 (-59148712323484614683871/15500000000000000000000:ℚ) true))))
  (.split 0 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3305269090783119259900723241407577372615145608551524033432654201228197913527264904612653412804431363070421452411679606781047704489288299808835969293973772556262954146589109112651533502944964449325005445206998362622654421439988185263820037228613888 (-7375869870998181408981/1937500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3298810702053972674042077272242600508905939671478782951263872119857371857683758938595727541477778569591785014651057142534123294927737880318451554358382910445713240202407303590823385415168051900600751415848048904509849926123334675416768601517478144 (-58891658443248591991263/15500000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3304495601108904836814712654753086986756113257460953108876391112076436079715064611347545026433243903309640130195833287606881275003315372530591187560045845599015235638737213943230454175670381145245154609874589378193381371137487638848914379771977856 (-58993148114631385668993/15500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3298666271819479408139630688724783222746337682158475825952740103104840194353003507686127473978126972004237219662890408124372954356083161249336079783537607905643311062020895083094756974392492918717468428460733755406515612366997829557904198888608009 (-29444540503501623298659/7750000000000000000000:ℚ) true)))))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3312767142778235517396486102733912451111016568176028507241764868636568967845506058013433852989376566435075197072975144028198891833334805123855085969059781043180494716525088596289595505923189373090697143325396669340934837433918972788421250089767182 (-59140815372247018360857/15500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3290527777875629951305761623198042098180213366435864000467950714647571737804486117756597564039668289396428872290916399933408017004836696513691608440505614894526494199661649975611779865855737586916821208621422307270932133528957151615512401658249486 (-11748758080023594896079/3100000000000000000000:ℚ) true))))
  (.split 2 true
  (.split 1 true
  (.split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3300793055860391443589324410784497417946397414783582878279574373158274817561166795482940131779777459110824422811817683844352993098784432920447561881031155109994515717491047639506147271451768990693602638956624848197598681655011836207362325489803394 (-3682940570874480045189/968750000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3292731087800931483021420340645152152068087576461555074072961064118881769509334020908691799273606000924300192793478867873641602027583990480503643167439495071223393209415391637409486071947228622471234926323504043768915050994980910956921935642394754 (-29391561932246533896279/7750000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3310350039640178935109765114532742551873270422131824201524850237517636470014798108258535753004676662335471801507683361703419747110278941463677067032946922665186381779473986674653041609505141939135004291291699389350603734015947978788610314842763394 (-29548832321812769509437/7750000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3299952547431740362390134272653244250138604755163765381538498263758893548832092158761788623598150169278641405004048886957655026605780147969591930387237224115701412587006577344279593774162285287876978747831049030729807239265836267251553232965333122 (-58912044538421327708601/15500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3311160229440705327830115829377971254195305169369360112258298256583505276574269262374095996798457411911310359989243290585041106626841218383675083302457389792716870176142612421399074801535046782774850339940579299031924112088260009017820334681890946 (-2955606431268814167099/775000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3298095479365252089390881102588584653262550159216296950978977507208893067762292533103325911318861622879313219241011258947266420705065088445134589039239733357488174562921559695251549096521542497218307845858046047565383909127882156522434714904580369 (-58878891522543851413287/15500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3298724304382590420087918554160591401653055030109981808549767775443365005292730337504637787113628041221370843155416806725708957194679854454181624716544928828821682880882316199369652459145647254091889358511528745274154097603394433675122168174235921 (-58890118095275294545911/15500000000000000000000:ℚ) true)))
  (.split 1 true
  (.split 2 true
  (.split 0 false
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 3312840959781761658629195001842457118393466811706086888585963288782636327833499724884039638093401925455580590393944147131560875985325437583988715876986415474041212664861593278254239709735457941579693424157593779177943132236076140949107860404711552 (-59142133439487523577559/15500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3293084753035188470404751515874260470740081787149925381012772813640205561902286222528264048809325621028641428553339232632728095122446527164418014404084107253926087843180948643157294388484802351925208045185966064503396768498272895298166789044195604 (-14697359453507305398759/3875000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3276316129317720920801848816694864741069686142635303363264625267021175080594669093926781619045701912161270943450592205162142065155696533538414365218217648949595252597469911507168825948376942244264176056579615700296483484590550054510545942136508693 (-58490078058140078871501/15500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3312594269294676448184804370898708833916625529293049885063833495870585083521741194174407641049725581015088666985997275165071232648856456317975755335832562612891509085096962027571904107395458386096070858087620236271606936476091031023017124195488022 (-29568864706727074039689/7750000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3280660835612438904258330040063040449689264668743138048655659625377318423404350642490918059393373877802530685557934693833678382347802579735534619071372048267777900241036093177491578054354871638567078230765179151078121354206586077027715727999127831 (-14641910187708062874483/3875000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3312135166082200597180586711888893984286851832739371962008276583594919402942638789888484491985581952877395960152803881035857322616867966207105310570188568119766810225894320203459384184531241769270520612675054950503626708005272733411161124496757016 (-59129534909363956401939/15500000000000000000000:ℚ) true)))
  (.split 0 false
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 3313833373914211647105164494806562191868536224720006481593236782369980415277568960139260819210898959257959690537752626578534505894377036843889658701724010917786376944532468587378561229008125857713923639277012637760682992079070426500259608971989267 (-59159851183828891890279/15500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3269529471112412576795365878697964755910308444495930827543156972513467759920198130838769669399275936033319691485136193416698524985665240133143142576888689164221263579067939509560545973741459610489247855352415644903323177280105355851466793894301971 (-5836892202231985627659/1550000000000000000000:ℚ) true)))
  (.split 0 true
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 3296687694818110897385217318661389252139802457078622177483616786156948021686493717091601650296841271729465831527254468423334915386192351953617520024589886515288291001074534323367772665639894970316500554816689024915241093471797842716458024554197270 (-58853758910861650579773/15500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2996662807775299714861787011740329283213483433018923237347594434447553728601503290688309960168565511513985269225291305518112100520111683289095459691648328392033775885653466299455124993639133686497991286339599522902841552349859784958629110073544983 (-11797359395051843422083/3100000000000000000000:ℚ) true)))
  (.split 2 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3129110932896024235914486506008197003151848924152260843862324232504038659291819575829938628079525963631861649816214292638076140617663449072522098047444572658416557089199949506341878073768341152911246797711035062348916051933293972500813358425813120 (-11805970645001782640871/3100000000000000000000:ℚ) true))
  (.split 1 true
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 2801373152743811561746463399544147149035508805564009390822694953004274761897781024312133263181763677986540909028659905587827284510691725111961876143526716472403312849281835556346191312224397383821755804133465962399808640144033293879613479903154459 (-59145584629518400980501/15500000000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2513119681445789025986663502849338682011517014318836151810589752716882822580321179389016699817390597464247176029773906671838680682095883238592484013947126893186789537025157267031388446806953731114586224392033989701197274867752591981873877074845825 (-5884569299637217608717/1550000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2323968350450668064067122929971966341545206781870479760148884159449469522966814784777575804096974707411580195795510993555427363027995294906373033856549197964289878864343005848543660881821483255766085054634707839629221817177460734778924127210238235 (-11819937293741024987367/3100000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 2171546162049321323800275540112055477093064332017160937168602798430089945672044781582909794710515093459814524921206798237242204329378256468310803595703631172756737164082470337907195214834637477252982099350837907432271895875693006851207132349759773 (-585541388605004839299/155000000000000000000:ℚ) true))))
  (.split 1 true
  (.split 2 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2962383639546982412293628705521370309931284366680223546818862167893702277168657122812925449987745891366958600996418139844721946466794866532236391642482630436799496570453265409593741510485162093518579304112555151064539170616831295285508857554636928 (-5854900018633460423469/1550000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2446623298217864911863207793820004067219821179354881516724898079223665920384890038412913728391925658923077274505677771403920899284691982791972883495172890558246521180767374599785765792294648388242601382631816596006190149699538842627187437448896641 (-59047125443130119690061/15500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2251274803168392663273506492075360022390658514596274727813864842741149890597539201618778352910288087078040770911005879976865252135577139803080338051159119348818040912584529360918348487652703430155603143476008057404134755146653946200943134698393881 (-58517003868237977497059/15500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1985027212080100281990932813181516389901878516431968426903254098368605693217484381562495625760991866351700490847862411799107246263003504542972067017351644308910491964198539322549763745825346714616177454703657749708771556631451529394668744416448793 (-57269245344409762031037/15500000000000000000000:ℚ) true)))))))
  (.split 0 false
  (.split 2 false
  (.split 1 true
  (.split 0 true
  (.split 2 true
  (.split 1 false
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3313939853769686798436143962611159143718978587621524602769056253045020244571025325549685542054831208639045066421042822076877108839531707157507424052735127134464644081096316290435604375257626806656764681594924372349213788801559592155388618297856270 (-59161750112181688986687/15500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3311863574728717602096831629408757406309771060735202990814038039880029441892827849431512964871045513254713350984966095355733196767673820359570950531605380090464690393019694488440073926781280127283285791327368233965792536901068187005822356456231041 (-59124684223459155029601/15500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3306944507550173904602672859948632874201466587116639734712135908174187149799382079658299095336282534439659395337836016677849155674395584720015415839275969864339744652488351495897041460948463460436361264809159923282416400982761260858718810976833809 (-59036867700907661207367/15500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3299190205844156446697588661436815023920358121922113671634792984180194845220795587321279834603821033963028199827566270993206046094792911349032473724139237954695112184942304853553945058348870866538795783689497135659769256132323504974267682686259473 (-5889843541689809168553/1550000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3286370557392974330045631160340018615179349815726520051654545906194315030476598661268317804951332801804185945797343345137346514703961202269992114360410953964087009322537769159689092930236100248097790761684098169085054157761777282696690799761195138 (-58669573588244405999769/15500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3261493549984331197807600605525632539327167868652652386842981471674925372366935911263887903905883019116660930991712136888601771448634874556982540639452948390087863006376308689677685681749123226799905200406206598828933839621926159416657306995675411 (-7330813295166802020999/1937500000000000000000:ℚ) true)))
  (.split 1 true
  (.split 2 true
  (.split 0 true
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 3313446629077104496075838259326442036107868812781144343868719145229072294213931365127551514574256970241617647004923652358296248795176589769153217351295369102705101540398451296034594944771001601020429534804703582631291329474023262981040044597858577 (-59152946422336535240079/15500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3302111707808356541023157320199638452145491616129447390592867660995508062742757982893455036572383729592290993580104909306612990336220549700304900029785586744024608728504712110397299389355563026307395488062756187172200529720366795215030411126657297 (-14737647486680479657287/3875000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3263894634259589758196950060297009182986788769928668398890621932230592978407199987676553329475387795987349588793834415465362497817291281476140660042822734058277534157724261448727969010767427624474539995703832531024856231347774869321115178642014338 (-58994247816295778879949/15500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3100578837747838834533027449034036821050101152989677152868911634204651450928754759944530713795399216720668716852237549142548764708231144377644387802807477884348483351208084106098368385517342833746928739874118407083715852936237135447172514826440979 (-59143490130612033752769/15500000000000000000000:ℚ) true)))
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 3197064511699914039502242272884360663854536351740341568785496384883530084517343327865726052724972812140292415384963155031062119691354295077975262771629298354528243256120960951298840455043130092939555921114647455015006748111251738796851812241002771 (-29346283124072622221703/7750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2618773276163651886150562587162390568811408918331375082343504329149125281288199639804306926891673607600209615447682570511925535657361816074008579547846280774333408450998405666152148072633113340020221781564222373568510631532395021961170263881568531 (-29545429118844617546277/7750000000000000000000:ℚ) true)))))
  (.split 2 true
  (.split 1 true
  (.split 0 true
  (.split 2 false
  (.split 0 false
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 3311610919494346594774169452884815599131937860893519867692534501326276176340938417098741540304376212064401115184210231315046706562793122924330747372499904077826857778946021113057373402117774991302639457879369795746232119125849739574654956391125268 (-59120175006480499783317/15500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3299919676204340762979933521283654827757867374239907553218718278752987427104039797350302120086915684215288073963061683420171167671548999105348589010183182227186070912953257641320341713796334738973640384197799494259325597387665617877328133198729509 (-11782291496314711816467/3100000000000000000000:ℚ) true)))
  (.split 1 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3293604024659148756068011748468250161507162029160184704003173570111211412638931733659209575444515161303676942241969769718859508664558395645996187830479873729260080709483167543994519709643724989955530311816092661540810425456690431977669511726039169 (-58798708112585335795581/15500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2537901617554900607091605272429177751731335310553279030159707082866929542314413280033166648583263463233487634631793100174848244988639080237697249010639863012303050869717169588880218277966948103758024496560740780355621852284028613452489751737569557 (-59078663264299602428187/15500000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3198075341012848535225851110307191039295623210833644746657803219031103730407347239819034880294344971735860051767522840404510167505246804371746179088798299068517325117073239444876812834889631976476532012701258454873309024383746352956752054658154625 (-58453265062955190408201/15500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2933065786619903763389831010673516983522007978473633026822215082584788886775221373288177905229377240828634993581706054305769459496202813864600805347099095751493381302547433846581071821194958497164926905581962209532117873548538210844716232583172373 (-58882551718198664900139/15500000000000000000000:ℚ) true)))))
  (.split 0 true
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3129240490332700425620957318703789757864581846049181213381181579062148733458024428292866177825752253283029806371180275992659658169013120811636810884710991824474346815089592945372521495179251095550406601500228388658104870837200391172729325079777575 (-3697658080481991559407/968750000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2505327637736204164475519539199212558615598320594468622316398724554123484753170935015873714047783598109224153901366664806641457364031179097236997108780916246629954771070099163668074033559847360931862566038719895127103920494362437574651448292008067 (-29559073919043808368639/7750000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2884337057162466973372201814343954998857455372583282759967501132355779089998939472872693240289754536832379554716177122136168993258744242412974831481601475097291880059054514094871143789525053522631189822791234228432926261301709076344136933005730082 (-7395213879458276799969/1937500000000000000000:ℚ) true)))
  (.split 1 true
  (.split 0 false
  (.split 2 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3204795214886103026048824597956675465358803681418086221318308972958703842445643779010294066136840496040750915352663649949929888317817383889046639252405961969061857710097240070161414299846064143841551944797510319212040980567030004985743114134872362 (-58419297819544048166619/15500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2466337647545713631247425753559719728747117582307687205331351640526785516093983111670616738600197273510856880409197400222669146810007019324789991958925213225648488945914497422359540697215853800490429772286331506286618565069481004119310424172355870 (-147126645918748546413/38750000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2846691453288143771463406144835119195751289054986211280712999039603985991665992634733003865903337044517579137743944520001879721448030079835209198758307866318988234069144186136184543283062598231089889226931330868044232570440628212398050646916878634 (-58902266024814459216729/15500000000000000000000:ℚ) true)))
  (.split 2 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1983141752858408639865886436746151808455267133770520610444202246948094717464121629899286635131120714136890144796958157049967421688503423251184119438863156542365712022138352628601360759781216112629077040223471521234907289847328654505867514983149855 (-14752930778885836745481/3875000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1428304085977889842497352296669088476190655628875769727194357453340924781434694906179788620062692071215990455547318995308909127858109352579326826208635009621725723762452074364897453646674617876677378391763971555166766905001984884139682683681394988 (-29342112042895457431821/7750000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2095255715872202988354879646646209071804581273433197628777152098751471146810891064448715269823073863039933448566257494790617146335260983276570135893165943040863733950727547551567654051737290876429060949895722399102911911417858506508707081963954307 (-59132454081804776349981/15500000000000000000000:ℚ) true))))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2952853197590268950326480141874630724385761411932644957963810544004279257883281219012471670024859921911552817994454764769290867208218312138763062927252007558299460863194729643435640448750172143263589011707220155810228108935325393448448404783386752 (-5881589439869265359511/1550000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2634158234792433605170481177756564247492348711696236824288536489848545503414036086125452780088585834539159780543338596059247451256783099260195164425999206569383018821744422947338889855897332580898907766482843950654907235816759364315375337140703363 (-29415431817403811601891/7750000000000000000000:ℚ) true))))))
  (.split 2 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3230943234405219297050476206763734551891680919578482382094345491835309006414766148003253340442797273726289872816849655904798210505299397170945687415534841118511449495651429952576049041394429403440853816889906782761563026014385442719267205528703258 (-29471729421189250494273/7750000000000000000000:ℚ) true))
  (.split 1 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3082430742497638215429807973849136392731985005103262642460498878585679683771519626203001147531956422425944852899893459024097743932954643996095246933989519256268902111436822093541267152207269039101290175690762550969044142491816046664136901684781185 (-58896226350599965720611/15500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1020786300157926841726899938219918678634359967515297438476625550066375730146227528554031938613016727457457844218125236762143184870993835252847694612273304207870819563053347205488279111126064208798907262332913326529140810277088383778479683360313627 (-11819214861706674607713/3100000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2959686922600578187312286219196387890102936144991591617804902838594442975772998210816453121568434640931722878493450608849827580792721310133593481598770446178142878322348411266655734087227195733963651316902111015494007028482916674709451971314864257 (-58847817582399300475527/15500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1599055239520929005552110977286631355589530264030023757115204127196020239733693121077294026165998364215783257638014552923847586676924883218882108539122548241660522941160961177687791038950669538826002861619705252419265233934301212602497719085297947 (-59010107651849520347139/15500000000000000000000:ℚ) true)))))
  (.split 0 true
  (.split 1 true
  (.split 2 true
  (.split 0 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2620403605692491075821717146831966773904644556589167317367172020531837669011752673747699432834195880870400125502047346058566024036172188893138775722982451046467904126082133638708518258425278556638215842983918147675780587968532488548729181439701293 (-58850484861666850232811/15500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2112997583180625479201494046994233011931598763850199901597390479609446124558944366722491075764262918412532911999320569243344186796396205646478201409032653196631702989861136328466062790104334750502244272680482426241895160351238912581187081062158637 (-58924794356244056778861/15500000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1786238256005643547805454861873609803649645213629894861217698628160006824599108333386466643407866930536254129173174698795653171187503621886557231175881970105475276433609674311920701413693699229980037906659524725002117153161887514400090974235132206 (-92264310002098478577/24218750000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1018640059059275234182547441911196179825746828300891110844543683800133653892538556746642036854866211922074147844767862894680342910417127314872797338835789695528502596376787401978646929149195137135396356357534705331586845886010222098517601051570478 (-14698150038899555777829/3875000000000000000000:ℚ) true))))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2276103024674564320064646316355908912466360164588818276805630553596718058899258949394352234774529178841510657585323636240646250801917253973669941088091930796181013044141697149220285710193763599334749018587441801941714801672208177519422966883438893 (-3695236279655753316867/968750000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 1696959715872119347001995402964115616493091469682858394740445824275247052965549970647268037238635552114533317793356429438484985971492346313419529856783216205745190875675727389026457560006752010709499309792690791409770646785104118512853670621827374 (-2957664524155811654859/775000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1213059824723518130870034837352651606600783849301527608237137526852008337016728437465490259472502400019666376214079199117595775769685850023734736160225155723803221939667085348352476551680879925593906655068197340210277800757274219147527459923743022 (-58893750599009151146367/15500000000000000000000:ℚ) true)))))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2360550067412839550162404728802157633322597205068915591328347456503639430783829998361815521221600796213235932360737539665879910478786860700890122578568908342372814035492876140914909603200804234731137923222793761295794135277316717188090858624799021 (-14765869530149759037717/3875000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2396350767137628739676978553419500171746874688761880834624995262972340040821538574123320739440598847167052521266329172323299703564307125705493398604750965735685308487500237351070009518426642201581508367903232788522075170591363231190708573127647535 (-58809221303356912870317/15500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1509096900525358769826341302808046369867401150735270387780940071499640329381975458133707708821490943014467486310395446821225406567421283573198407745944047668655981640576102109112277257191544258447970235488756061104351167390010390138483713825931567 (-14624939107083619793619/3875000000000000000000:ℚ) true)))))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1400858590666018923350451815614682450239036664797111537968880105718703760084672796298453629356704583393243264787116520145508782053070820924371317848028028684110684692982850867645443343236791369485775613520259937344756610036485542000197226843074849 (-5914016003992114593909/1550000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 568873473323272087566557628133447342632180441676072757583117256899205288067838456085686675987987952916942880828346845724130411225983823301829860942721366908368151640023713045002842265828049574556142844216304440729119920534163445862333466331173153 (-1176188314247927154099/310000000000000000000:ℚ) true))))))
  (.split 0 true
  (.split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3131666970366052855212251503942767724120292049803592474806300349833309239709220168823229610592240778688666039496801609628522798262177948880902655598560441164701032004366046224514824847909296413964838868817599727153902442505508542765542905911726359 (-29257940279669147935797/7750000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2967600787808220290525442169350346427301658874361418602035470688893785013467789300757555381674981743121775465466503416996491225771893975705741450962356761437567704236408034041511627620710618759434250199048506942475407849219776094975592862734373157 (-29367170412715768267173/7750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1381708548106484168028387650490324601058416712749068532168924487269924382656818617741969430040054709078584577129085124009375253387614832058185990317673780272685375691655531821792776876184785148433564545748841231808264256735802113825046041048142118 (-29547073598631422481957/7750000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 2295786716764180069397632401500155537502993155956401245544577982187007117986975052741282893204814778070282813008701558065739503916245313835250740577442658239134637651602794332026183976401574365381646194610361443697562791968579136271585579165323394 (-58912878421647562771167/15500000000000000000000:ℚ) true)))
  (.split 2 false
  (.split 1 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2834026575703211883424418428462625270469894407980583180084491147156786505052539446388650997984670738160464917903024419580788122644678960201868107756577474972230576971440753658982099249052766207031506350888554672376928893299141634633776832577032480 (-59160954457521990665373/15500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2463888376447405298528806000234651770065842454915962228112071317980337997945255720289764360149652440431655654093034119613920680483803892540481056903477073499954691275992545186907526379945207638906917332675843968568437140471154408650496463488385153 (-11728676898909520087677/3100000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2434851778285351444111225525970837767153064707928390607494516486573379671679010648169426858230980697436011129500778928157446939879174534016789756964655331082348509699481818286864577246775278878330496137575224698237205438514400466018894490381078809 (-58601433107261740934163/15500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1848409077433413820039056186744764003851859157576884967069743918598322352697081256182975465002509690467342018389814103375935396238525389870424482176864227918693551040102846704028640303092805696490675294195584058827372578789925360683828730785190169 (-368597161941282970749/96875000000000000000:ℚ) true)))))
  (.split 0 true
  (.split 1 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2575200510725645417169292615978649518839049828415208071917383328652966360928359817113680626519640359602969212653795508383039262775083362926596943041352744422405812969861064899293496868984655359705409785496810211128353388338476918710458164774899990 (-29559043994680172336121/7750000000000000000000:ℚ) true))
  (.split 1 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2448656157024226608663512970306339478809882871881987118690486961075039469047130498785590622308115103605332739309374663487830134769029040241471401729059899565004649723881849932706789518486839309199894576128108375378381579219090083749095438164705410 (-29534963324252720031051/7750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2419400035324515203676083257539506363632492144966638746452768258952148874888020109836493245599246598410595511420745012322923107642055509912629112206250645969226179034127988106385266792477701991977753893556373531567204869247619696148778940471447843 (-58979922601806402815997/15500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2392209617611633639348597607786899494028822468548755239472329725356719083462114956355160981724900051721024720522320310729185373175409579089404144628314611715610059920434798144360593163770025816073677156964817031546479491085347808908909526565540118 (-2940403625915876861133/775000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 2147186264369334303250895467697194891271115268642679605993972353470419965353205251093513149513546297846457170781556044980373869832866086197213280529427265258845050262729955323744665806579300060224114398829332006782652790097758081744292156634132610 (-58762521610173563793081/15500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1969948903974436093618829060529018564267730920068975239090274590156819391956485809747805976779665698413147467940903541576817536319707292020802607086501767608372465603829998798816126790546593960095154100349440230924543863365767015869203082434335001 (-2362678325589135208797/620000000000000000000:ℚ) true)))))

private theorem cap_checked : ∀ j,ClippedCapPowers.Valid (model.capPower j) (model.caps j) (25/8:ℚ) := by
  decide +kernel

private def supportIndex {n : ℕ} (start : ℕ) (bound : start+n≤730) (j : Fin n) :
    Fin 730 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le bound⟩


private def directSupportCaps : Array ℕ := #[863289612287328237111074, 841928751056067860775792, 868963839576402595542665, 284918561509286234184809, 440477413662224588323262, 410421362666762358964731, 870609310728409695960119, 275724066861121518118306, 299379891052447001811315, 871202110718054737117784, 878477675947960562759839, 284978044982321743027535, 268991311299456954912482, 857444949071998118738461, 848847073002129746035695, 433446231466362549893403, 432176396737142488618944, 873770603618711919017802, 849038187628782722371221, 410405779748481478949128, 859988471729001311340106, 860008866381398281156682, 870830617610986038814417, 847461711735191755995808, 451425213455052725681927, 777688992902165790274025, 857845568561638634158868, 887221560445341960562571, 247295580459084891520130, 838856267259978013186069, 494243799416622527548320, 971825660715972508987640, 473144993775649990045988, 913472808804746370380146, 776343908334792407598178, 233297329959611599700852, 323175865156166996366870, 876745269886267018608121, 228074361357327000967614, 751961531468096198412283, 861109093252200353452530, 426428722296042850430040, 868596327835073130657980, 283745968305010167557798, 852285857249937415888073, 498171532827322947065768, 276354912851606823820657, 865695847513821203924592, 287689248936797327855790, 860228642039040595345942, 251606750019753480395199, 428109177836642645796928, 276016242099326014194154, 444041363955649148882132, 852197156541691674588722, 877837606290995176668207, 452495953232258649934788, 827148351926035756884913, 840283154160497445757194, 873464394700584794593075, 854531516649328906911328, 851195553678702450078926, 869949049321343888702402, 473100750617709102740046, 245843385890159188312987, 812330641966477480576206, 474999810232316835126207, 831965399485970107322574, 935622682634470971149339, 902776777955643303323921, 713891970099495163508989, 808670836459404760327390, 259086995428471894007199, 406434541877283196420306, 417145906094107833413472, 987984662824720524051980, 899992272395295226923805, 242757914805294152951227, 420879693092345924319093, 915957370563553738283795, 919810634792591964929180, 900217794349206142391107, 228201434246994678088102, 912035332079289573498968, 391873052639295541285448, 230457089080565203374945, 398228082330361247857657, 923082697893505662513757, 850660673423499041550048, 356482382018282072624254, 301224583310369907681795, 354515224788047404680585, 443435394242989978350432, 653592252501055046292052, 790870002727132721909083, 835572493713681043989985, 238357719808727997506687, 864069038785443268218737, 246174994399488664531497, 225117694687306513843255, 813761957260949566616062, 854398914026449827641734, 852455556462648949431447, 401657049567951184441324, 831751225633618681396826, 389022236864988297022279, 833808780681110435624600, 733316282922292698253249, 829136691763879191640467, 274743507716415211460247, 143877440121979498205069, 874409627702112987803557, 330844665071163235934839, 872899790924322846307632, 870028904048525528613217, 839618907131283478128833, 585414200888169569564146, 1253249241723431877069057, 956874646928242745417045, 690857283263803504557507, 147955449090592049316796, 730396239394952617304811, 1102024924208190854056802, 552118079846125333877870, 485406562115259914159276, 699634798108132171602339, 186878205814468848743247, 1075984427349239475958284, 134726990574358959332501, 613285484000733687564961, 209104047549439199679250, 1015907467709315194534285, 173411615661740131497663, 676225163466953700065467, 1015873186236744660678267, 177509134633326007049205, 719269271465046367891764, 147222768951699392851957, 146704746165248832787935, 1092125144748738893451520, 559991758973302052730118, 783393180195701552394368, 553276495705917587897202, 760528459083810378295161, 777402834398264861447487, 1034605242746733693727728, 166446005771172759298046, 863863079970409637993961, 729105494103520994277238, 899908990459034834900518, 773520227332413835414989, 483067142096221591343395, 550949863810205580752893, 948779207514725522594948, 753322934021751934267344, 1083562292644382754664715, 140002416725832864127268, 865439109604900930927396, 111924041616294827700796, 592678741130520209909556, 975261130022001388997131, 972063898448570155043685, 167735007611475408272869, 512407627062210586130033, 584941341215461161761999, 770466030594152490276847, 139732327968726619080397, 574661519238745314595235, 618911322126139282359269, 1072736012771459397003092, 607252393502889798486587, 372580545881926619128201, 682650480282097964498100, 553758093042284293789949, 229803869012001631440753, 181814304597292774959028, 1143728868767520969982084, 50077184798684490871488, 113152297479725984817437, 769218060343410594383663, 624869066279817561583298, 1141888679932574907434033, 1144418582877340928792357, 319772964285220782903553, 120512298919043139969527, 282951677913526261002750, 1043198329486774284742263, 1094629649886336804113218, 296591297876643605598085, 935004915106875152349924, 1371051336370479189104891, 106129675114060691789795, 351380847165560511139198, 1145563887446130236045166, 59924815317954451247614, 85990190151052907753539, 1077540384414701920958841, 1058804847811993063979331, 921229663408397055775056, 1508745598845259897162825, 18939376325600575419794, 186983015689259183383165, 1291651866560689008889004, 1261810059042236899737369, 50336346029272464930449, 1261714567647518894720449, 264267756876086443442704, 265998057645926677657159, 1119305920258833178720969, 1113088625492795311186241, 56581145013788663786162, 58127554841075953583457, 59275738602314508295204, 432549222742542239069169, 419758855769532864937800, 1031703536232712749153386, 64222509343352082771967, 841117829785049819636916, 868521951067947082022187, 831206618953051322697030, 116567291177053126619847, 973732485262307823243318, 1467677002039463452612985, 538258360710526437396017, 1171566983533659600226124, 44996336349772628302329, 726171668619632004457570, 1507518005732717341757381, 32933195502305861255711, 736916214381681066826046, 164780071515293053628525, 598917736137086600594130, 370020828403327533065950, 798621293024723120442001, 688574568938553748782072, 164289863988790088441516, 331535407949366702541887, 697920427891194308752183, 663978267489418975164359, 167542597669535046123530, 201803152393864248887410, 661665244823663006654485, 255320219140976908506652, 106616783175444323913125, 508309346405799227169645, 175630250619283161215984, 571799823958002621086654, 988287556342014570176152, 1029206817923743025910856, 71739104616243094638589, 1143454005398468423284683, 847900448172193707736523, 908115923463195964833710, 222005056767823045177602, 17528471079032782845475, 698997473076761478844078, 731550932129644288154738, 674563564116210742978580, 245540747330853870111980, 808663294021683126602542, 71093131838779761045252, 743253150271117105520076, 53418934762811770862942, 844092226559995058841273, 282610106442333706315406, 735843528442533353360414, 466617528821679354899760, 123194438287406377244, 840568324415797160712615, 1151006193131144518610, 1076372002444729283518877, 428629397206565347909867, 421368117492711779893854, 418440309289629400501653, 1122049563361185917436723, 819947689311232770730624, 441342032654389268836511, 569358746240006772650323, 126094745750817005515, 1099142238285224740255356, 1050817551368314128063933, 400210044159600551916622, 66595821975687021, 54217731122167770844, 643709861644600176806571, 111971295529442690959, 1069398214334661786023528, 331660339863923025519942, 867910968491136471994667, 847305835469246705867961, 11374518707617643480331, 562693599190234148315232, 475943192216467007898762, 54498574467590632515844, 13820280349386814837523, 574513242203363656332328, 965574534805128951463258, 571657131443910105812037, 698702605855037222456047, 337412558740971818140240, 63687719724497235788065, 51506167147538262005296, 902788374930944652702609, 727036624527788753269064, 28999120257580122146233, 912433488450295569829115, 519595515460477187963582, 514482309287712593245685, 272828213141992707026584, 1152434669866511362152879, 300190787664134506080544, 109404491292066346806304, 1090103446183636426586304, 1062717341706658194074506, 1065672153481386126602131, 152707431012779016067205, 1198882003424417709012316, 1003224773251735851967390, 1140585912284536927047601, 60062495144042737723483, 1059425880544020976174484, 413968610641742473157870, 1090829855373784876065521, 1094697312695692775909598, 81340904865843883892254, 332051377018453636827327, 1260837429316077279373651, 18075309345799475704916, 1252169513303088036735010, 108163461805283847739485, 1170709895743838009801382, 1161182188184150400106273, 272413197403385214055909, 75846545784156022854497, 1285911742204145614742214, 68312114410233802171309, 33013947320557284513063, 1159769899062591920693017, 247347441486787708138416, 63754726064181893911781, 273508256919596417303705, 1016748600132827429055896, 272522887162750869356209, 1094107740884033451805007, 33616909725842676429618, 1130759849397704108768761, 1227569083773814576448844, 391765936747419627564516, 919707377363372865039460, 33729552314166408966653, 870477533661852591379444, 768212118853815611900899, 1523855229778786179352252, 3785358943470773047, 1273558242800469140363641, 1013023001823033112087450, 4524410602563156842041, 373466532945046946457983, 13174852143523504657014, 43085620363648050853743, 878776586918464741898378, 867049345975866206903842, 180544284568106388402482, 39394523900730995552256, 162952719794615493346325, 792921177438319887042828, 1002299155650944812967300, 127644859375673102035758, 835414134809039779651639, 936915788155631568775472, 57935609316125812076051, 233389847245355996317894, 824053708164825869834489, 14474990116661771449335, 235686124329364155031600, 950240378010266441194770, 847947141589831204549965, 36949356969025066298622, 913470991184953801040925, 33563442877612020835521, 910959345618367900939792, 923188366144051168647914, 844753014622396207996781, 22146591143043134034, 876613387993412819350658, 549201859711926657299715, 84697005096728971195111, 576959697302285769379489, 243653660059680853459814, 547658096742588694573251, 757021140292590562468192, 117308453502507490331934, 679300925701295473304647, 89009634876302571775071, 457965968002786048318563, 1127391773249894098455433, 161396194264905862068, 637884105557024988719359, 32014977285520414175445, 35275277870690005491995, 550564568709432889402428, 609643653154219568485729, 496768947014995456600779, 1026629154577980512501974, 46024287463992693799169, 58984602664231871758616, 409019170537101070011243, 443662299775918407172641, 972530277232723491749797, 434358028984813248294790, 929545814879207366298369, 406553611717883481358760, 111021786241403606784357, 1457626967328571843273421, 3393740004568107963868, 89288119400755427112830, 58742959359741019298406, 112739119280043934608044, 1264712488045368305890787, 1408910899375833238924708, 5740834674500426857806, 1337315629975038957556551, 1383555489537066901969964, 1379744438071225086435920, 61597756222765774328, 183316505540812012092886, 1211345171726505605653796, 139179446368801820670349, 1320338750307026821958336, 962173136211453926909, 1347630347650045518438443, 1417730012935332475657971, 1389852677324068103699351, 1369578967138298766937942, 58122329126176769787636, 804711098373962278075, 1454779178789488155545202, 29239087543319346311774, 1469995511080110033277785, 1530115375326971564371053, 1556349024866392843447097, 18796448170784660511, 13227511145993704935201, 1553759923516994311590103, 32892623133141558993998, 56007651936639494753410, 1651273932660382801782349, 1420518116876086814490347, 125564688366272401746138, 2309507824199868264995, 1541358091165015974289119, 1512275646384902247810271, 1530150523252246813289135, 61207348085213343835746, 45457061097118388187, 1619129509496751792716884, 1679232567422089634653512, 1584158138583523517105582, 1562170250404334028417611, 100234371833084321743562, 1692198809757683768812958, 1647115598065326034041062, 114856691470798591368160, 11907575483666368962437, 1110662914259013358605370, 3892775632360669117058, 1061390710253795969269217, 1190573060582221927631112, 1119487087262106119872484, 1154524340237953981852579, 1372852092955804816597334, 2227507151939602211512, 29414744837321831613733, 1271969675222454013437325, 36917524942434831394016, 1231172989302178135998527, 1774139305380279554514, 54795390974032215402604, 1094455702480290479175408, 47433321299030105429180, 1099498707054691185230725, 1310179496604887724550065, 175535708572958115123127, 1272573412561907672232648, 1018112374692808366452475, 87919576107892029699, 147705910811272117475236, 988160812818371163660719, 1046625870862714696324718, 991523722965020389157673, 127479038289446321978068, 1102454599528432874292852, 1036465701653422908641411, 1249969392834647801655061, 6669784624922884960251, 1153335894474945811662579, 1175251216256763532783626, 1042727434385317409706055, 116223065535219584756789, 77917989343467615144784, 145829405654039070423510, 1156247412931979695519348, 288401068926016429272, 1160704103065635929370607, 1533260709267338369941540, 71184267676964587483, 72419707063505744806614, 84965276282237950967104, 1260496651053056233916808, 1280863405595452250355043, 759801869702416129960, 88998662812595525902502, 1524086370460914514828366, 1377242559454526671637642, 1241130524194903926971431, 1264379974892347227298856, 1239284044270778837641740, 746212784359034476, 1164671994138109088292733, 1067419404706269046111843, 1165375132847319741756054, 166320369766712747329612, 1026041556462828881940560, 1325748926859580927864595, 820600385471647732611, 102520433761513280559230, 1227399855569979492434664, 208347457755977972042068, 1430116262415800918488770, 1487692364701433605198, 1449866690755604891558539, 576577547615405034742, 353062885843310045982161, 1266424504210168733260573, 1628957353512946073982647, 332792958662558283046936, 14708584271069213902785, 1072285116741260049078689, 283265106920172851253339, 1050783760765567116585585, 1144609156875389383736614, 10649956939781641765039, 360251388711978696785813, 1206462858429714077614669, 938176171197615013755765, 4143608740967207918155, 1642859389120918161974860, 1631760988764691077894519, 309398614227219374988664, 12823557658066373871558, 265943958812700535687202, 1661550588578434846590139, 238719590427926898784663, 267042301464310052572705, 37115311541573612146, 436702334193010902560006, 958718440664396101404500, 1617494431452386268260768, 17071227560561424336977, 1352347636308831930950779, 959937493018152131436900, 27790009168438655170979, 369610516215919441842304, 13781815242359037312216, 307054220788106485256613, 364899715588554338993229, 1746328365562741677509487, 694183557607760654966114, 111789096712554996499, 291799734211398851901045, 750030390081604299986732, 945939332712049712044990, 1097890363435390894075022, 312306352176304553593898, 1326106707704233594080783, 1316197869789153353974387, 213682383158951170455818, 177918500464862038457, 291150115990759874887271, 284909244295375354262624, 1182523953209440104729572, 112491835232845874220, 1174927772372286365130306, 256462709798646798753572, 251015497990239872852510, 246586765631276262908919, 255195126008362016169001, 252877012048449492237, 256649861317340484706506, 1365286457211240286581014, 383997533442492098847879, 131676534134170517459, 843940620116015307897159, 1220029498602392499079003, 1243720882603811228669809, 154194601169814103481, 236012693279584673913274, 1384997974198819886152521, 89774710614285539446, 910563683960020833471136, 243079831430638130608822, 1318045840954014877565611, 1172969967477505340957661, 1130556286595487434730783, 241622196189322047723983, 273972074595570519180196, 970046885148946640006652, 316051979153152253925278, 5918910141148974557401, 1160172196690006693180017, 1251460336520132178270441, 1222778117454545340173340, 5673031368925726405082, 4479470415013133938464, 1188728364237297696562142, 1267830510748216798349779, 1367032920215086624103291, 305795104045485213691176, 303172585612906107166021, 8997435708428508055, 73471499816305383156, 311650233077266364769350, 1232380732784713308482415, 314849248382681448417612, 375558749839001177285495, 18820625677708072628790, 448171235843186510886500, 1321610151726458764254583, 5714015432987391804695, 477929004183473040916285, 461918437420620323681602, 14204469928473044331210, 437588785055066400218947, 458953807729193496877669, 1363782507156210694754350, 1389472266842284686164959, 1589105596429201093957744, 781165749080258724418916, 9128893394661673022875, 7909588780443448577362, 347711403153904590326485, 1690622027541941218975154, 1103189984116970460743088, 461872447050966380752968, 28287584002042225148, 361875582758988324196961, 359202931217323024920698, 1673469906291939860792921, 1077583687975392262147988, 1107079743426911829510196, 6851872068992847582205, 721441190917743040609608, 13510913244627845835762, 297930252142684558184705, 10889619725234803186202, 8465764605763012511868, 323979810965526621004723, 1745810361901198644408646, 1205008931157521175910374, 1499066624524670951744662, 611295213034650429280782, 334190984057907414184063, 8040625765575329217041, 5947532629097253436963, 371011441936130090687803, 26131134843498400403310, 1467146135805434652259063, 1482220710730388550317824, 1512976316129166526507444, 1400715773565117931193687, 1404687335831079487656765, 69808251971771363046482, 622093732173444104959295, 519165548477181457973200, 1674749864590068923718749, 1273244429000695847560474, 612795131070597564478362, 556469565386140959470926, 1579192218481556285194197, 1658097120655269975477539, 1620762262344114270411493, 1512703198804759338882373, 76080845986753720222768, 12567933342374474078135, 958587254445528775377906, 1473166856062650130890755, 1076594390229036469059397, 1139220942528458476134184, 113600444717328569596184, 508443485235524850589781, 1360541392649947488040993, 29030516524809784404092, 14772678319933570842220, 1175325620229981355454993, 1093692666416852655356686, 109246001834858191979076, 1082550387759665879332763, 1064760034503039652526982, 1052830173896720461717806, 97671588365522008448962, 1098112900380238558671640, 49106915534155368034658, 62882237712481344436596, 156329423869806410390708, 129190624815530073777282, 1017102583201733348272857, 48135633057274730977465, 1073835340974363845539663, 1008481576793653996256100, 992430777958725656872636, 1022957545345226860503659, 28841779090952273155389, 1136296651126651905582470, 190484814269390007320933, 50329696525171625676795, 130323965135000521929501, 1086045126895402418323664, 878516116469187240321992, 2328006184966281398951, 315258860628600241668673, 369686122981807399723090, 1218446865142135234493701, 16323861910805900952075, 877683227626261698335283, 11736247371963892913, 1207933569023923382557336, 1101929894343121397463373, 5541038978594564604993, 543733913264381839297159, 13812549086754931974554]

private def directSupportCoeff (j : Fin 730) (i : Fin 3) : ℤ :=
  let word := supportWords[j.val/16]! >>> (86*(j.val%16))
  (((word >>> (2+28*i.val)) % (2^28)):ℤ)-100000000

private def directSupportUpper (j : Fin 730) (i : Fin 3) : ℕ :=
  (directSupportCaps[j.val]! >>> (27*i.val)) % (2^27)

private abbrev directSupportValid (j : Fin 730) : Prop :=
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

private theorem supportThrough730 : ∀ j : Fin 26,directSupportValid (supportIndex 704 (by decide) j) := by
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
  by_cases h730 : j.val<730
  · let offset : Fin 26 := ⟨j.val-704,by omega⟩
    have atIndex : supportIndex 704 (by decide) offset=j := by
      apply Fin.ext
      change 704+(j.val-704)=j.val
      omega
    have valid := supportThrough730 offset
    rwa [atIndex] at valid
  omega

private def packedTree0 : ClippedChartTree 730 49 4 :=
  .split 1 true
  (.split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3311789992147573212345316566071371253021826355552281756441399711664473783309009347474813287938429377515375381569513066319769230660104072014722338948820725703943014061893410765357586321966835683534388477362772056376035409310943176463823224271556864 (-29561685030935964962343/7750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3313919380881623528508477231691091510344566784404896044824103970373326327179971479807619875717950080350641144096353269243461772302292018313060593894887218088320287558498782113728115247006418276417902620487163402921453242129647550525004631989833984 (-29580692927066928074409/7750000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3314126532126875759066208692477859130899115489699651834247756923542812049947576631102817007750495649588188357020583891653917786725888273016994539526482875532505528780163999959726750148954466509665711312657063095820414530563526614516720972297949440 (-59165083685806657307073/15500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3314036097181130452600249314773701561130314196073229663017234230474820798072024068508243229208394867931890080691249030623703395025215771937648360145890229414025461622885401065838199908400872366974471487497905151268062819928108643211419935463461120 (-59163469521844116480069/15500000000000000000000:ℚ) true))

private theorem packedTree0OK : packedTree0.checkList model (((((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 false false).bisect 2 true false)=true := by
  decide +kernel

private def packedTree1 : ClippedChartTree 730 49 4 :=
  .leaf (decodeClippedLeaf 16 3310666509856427033736948708491189008725098363079283800963528615057947308656203586303367296794079725620152211357336698409966597105867736203437812308396993826605259939568338311518319693873024076143363409722386765650857172946489233446793721196073216 (-2955165715856034099501/775000000000000000000:ℚ) true)

private theorem packedTree1OK : packedTree1.checkList model (((((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 false false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree2 : ClippedChartTree 730 49 4 :=
  .split 2 true packedTree0 packedTree1

private theorem packedTree2OK : packedTree2.checkList model ((((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree0OK,packedTree1OK⟩

private def packedTree3 : ClippedChartTree 730 49 4 :=
  .split 1 true
  (.split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3311989693970451887666798948187336912313742041091130638650980023676050475179498961595909132195213425014653298884998467268436937479967520773000966042034370974205490123252627980229049287436291050070070536166743992556901398135296887031600076204998784 (-7390867027991174380569/1937500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3313875413661456750634196199774630296857837405262591534679169726671271622228135376884453964870032794311076615216373540246524030486245570809272331224181486727871669161912498621626602324257252887540898467623639550118319303488820627965085065317318784 (-59160601004587798238079/15500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3314007185087299957148431741081358506049274342729500274982310511856979472921350802576950913876278219633060502518493646208695080975446692348670867413822737445724856770142766364139414027487874447008835152492727396289488426341526289994774003807727744 (-59162952224271332668419/15500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3314008643715457655603894035006132927753814342151299202518838240229956270036957698898692429411775401386795625108874221904312016780454599499706431873694192637204778489556350304187900091370678033679226596271753745756372379266528110445165487135719552 (-29581489657516558742637/7750000000000000000000:ℚ) true))

private theorem packedTree3OK : packedTree3.checkList model (((((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 false true).bisect 2 true false)=true := by
  decide +kernel

private def packedTree4 : ClippedChartTree 730 49 4 :=
  .leaf (decodeClippedLeaf 16 3306710788434915813306938282701270102587620128463164234495307011053380722879479380275067539561637894584185870238924890499816503891402216684842455168199170320522300143599336225470455816997274680324799545877759892453230921093281567319911797520949376 (-14758173802382998779099/3875000000000000000000:ℚ) true)

private theorem packedTree4OK : packedTree4.checkList model (((((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 false true).bisect 2 true true)=true := by
  decide +kernel

private def packedTree5 : ClippedChartTree 730 49 4 :=
  .split 2 true packedTree3 packedTree4

private theorem packedTree5OK : packedTree5.checkList model ((((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree3OK,packedTree4OK⟩

private def packedTree6 : ClippedChartTree 730 49 4 :=
  .split 0 false packedTree2 packedTree5

private theorem packedTree6OK : packedTree6.checkList model (((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree2OK,packedTree5OK⟩

private def packedTree7 : ClippedChartTree 730 49 4 :=
  .split 0 false
  (.leaf (decodeClippedLeaf 16 3313201892109872802989413689809817363105232167828567922899756816427411178685277392833410357312826749237351049460748150627083228642114342645028537612170300720900133431050041519560630231689166518941195722192247799103813416161476008783503287265022208 (-59148577568370693391029/15500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3313209549907698375433745883277914824785797690316800397484228823013754064357478971638140426921328319953125473776639264857722709966779344736972774583741571497414214073980456954595483289798441994675907934113430487937511779633465302297376709560258825 (-59148712323484614683871/15500000000000000000000:ℚ) true))

private theorem packedTree7OK : packedTree7.checkList model (((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 1 false true)=true := by
  decide +kernel

private def packedTree8 : ClippedChartTree 730 49 4 :=
  .split 1 false packedTree6 packedTree7

private theorem packedTree8OK : packedTree8.checkList model ((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree6OK,packedTree7OK⟩

private def packedTree9 : ClippedChartTree 730 49 4 :=
  .split 0 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3305269090783119259900723241407577372615145608551524033432654201228197913527264904612653412804431363070421452411679606781047704489288299808835969293973772556262954146589109112651533502944964449325005445206998362622654421439988185263820037228613888 (-7375869870998181408981/1937500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3298810702053972674042077272242600508905939671478782951263872119857371857683758938595727541477778569591785014651057142534123294927737880318451554358382910445713240202407303590823385415168051900600751415848048904509849926123334675416768601517478144 (-58891658443248591991263/15500000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3304495601108904836814712654753086986756113257460953108876391112076436079715064611347545026433243903309640130195833287606881275003315372530591187560045845599015235638737213943230454175670381145245154609874589378193381371137487638848914379771977856 (-58993148114631385668993/15500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3298666271819479408139630688724783222746337682158475825952740103104840194353003507686127473978126972004237219662890408124372954356083161249336079783537607905643311062020895083094756974392492918717468428460733755406515612366997829557904198888608009 (-29444540503501623298659/7750000000000000000000:ℚ) true)))

private theorem packedTree9OK : packedTree9.checkList model ((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 2 false true)=true := by
  decide +kernel

private def packedTree10 : ClippedChartTree 730 49 4 :=
  .split 2 false packedTree8 packedTree9

private theorem packedTree10OK : packedTree10.checkList model (((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree8OK,packedTree9OK⟩

private def packedTree11 : ClippedChartTree 730 49 4 :=
  .split 2 false
  (.leaf (decodeClippedLeaf 16 3312767142778235517396486102733912451111016568176028507241764868636568967845506058013433852989376566435075197072975144028198891833334805123855085969059781043180494716525088596289595505923189373090697143325396669340934837433918972788421250089767182 (-59140815372247018360857/15500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3290527777875629951305761623198042098180213366435864000467950714647571737804486117756597564039668289396428872290916399933408017004836696513691608440505614894526494199661649975611779865855737586916821208621422307270932133528957151615512401658249486 (-11748758080023594896079/3100000000000000000000:ℚ) true))

private theorem packedTree11OK : packedTree11.checkList model (((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree12 : ClippedChartTree 730 49 4 :=
  .split 1 true packedTree10 packedTree11

private theorem packedTree12OK : packedTree12.checkList model ((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree10OK,packedTree11OK⟩

private def packedTree13 : ClippedChartTree 730 49 4 :=
  .split 1 true
  (.split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3300793055860391443589324410784497417946397414783582878279574373158274817561166795482940131779777459110824422811817683844352993098784432920447561881031155109994515717491047639506147271451768990693602638956624848197598681655011836207362325489803394 (-3682940570874480045189/968750000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3292731087800931483021420340645152152068087576461555074072961064118881769509334020908691799273606000924300192793478867873641602027583990480503643167439495071223393209415391637409486071947228622471234926323504043768915050994980910956921935642394754 (-29391561932246533896279/7750000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3310350039640178935109765114532742551873270422131824201524850237517636470014798108258535753004676662335471801507683361703419747110278941463677067032946922665186381779473986674653041609505141939135004291291699389350603734015947978788610314842763394 (-29548832321812769509437/7750000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3299952547431740362390134272653244250138604755163765381538498263758893548832092158761788623598150169278641405004048886957655026605780147969591930387237224115701412587006577344279593774162285287876978747831049030729807239265836267251553232965333122 (-58912044538421327708601/15500000000000000000000:ℚ) true))

private theorem packedTree13OK : packedTree13.checkList model (((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 0 true true).bisect 2 true false)=true := by
  decide +kernel

private def packedTree14 : ClippedChartTree 730 49 4 :=
  .leaf (decodeClippedLeaf 16 3311160229440705327830115829377971254195305169369360112258298256583505276574269262374095996798457411911310359989243290585041106626841218383675083302457389792716870176142612421399074801535046782774850339940579299031924112088260009017820334681890946 (-2955606431268814167099/775000000000000000000:ℚ) true)

private theorem packedTree14OK : packedTree14.checkList model (((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 0 true true).bisect 2 true true)=true := by
  decide +kernel

private def packedTree15 : ClippedChartTree 730 49 4 :=
  .split 2 true packedTree13 packedTree14

private theorem packedTree15OK : packedTree15.checkList model ((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 0 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree13OK,packedTree14OK⟩

private def packedTree16 : ClippedChartTree 730 49 4 :=
  .split 0 true packedTree12 packedTree15

private theorem packedTree16OK : packedTree16.checkList model (((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree12OK,packedTree15OK⟩

private def packedTree17 : ClippedChartTree 730 49 4 :=
  .leaf (decodeClippedLeaf 16 3298095479365252089390881102588584653262550159216296950978977507208893067762292533103325911318861622879313219241011258947266420705065088445134589039239733357488174562921559695251549096521542497218307845858046047565383909127882156522434714904580369 (-58878891522543851413287/15500000000000000000000:ℚ) true)

private theorem packedTree17OK : packedTree17.checkList model (((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree18 : ClippedChartTree 730 49 4 :=
  .split 2 true packedTree16 packedTree17

private theorem packedTree18OK : packedTree18.checkList model ((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree16OK,packedTree17OK⟩

private def packedTree19 : ClippedChartTree 730 49 4 :=
  .leaf (decodeClippedLeaf 16 3298724304382590420087918554160591401653055030109981808549767775443365005292730337504637787113628041221370843155416806725708957194679854454181624716544928828821682880882316199369652459145647254091889358511528745274154097603394433675122168174235921 (-58890118095275294545911/15500000000000000000000:ℚ) true)

private theorem packedTree19OK : packedTree19.checkList model ((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree20 : ClippedChartTree 730 49 4 :=
  .split 1 true packedTree18 packedTree19

private theorem packedTree20OK : packedTree20.checkList model (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree18OK,packedTree19OK⟩

private def packedTree21 : ClippedChartTree 730 49 4 :=
  .split 2 true
  (.split 0 false
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 3312840959781761658629195001842457118393466811706086888585963288782636327833499724884039638093401925455580590393944147131560875985325437583988715876986415474041212664861593278254239709735457941579693424157593779177943132236076140949107860404711552 (-59142133439487523577559/15500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3293084753035188470404751515874260470740081787149925381012772813640205561902286222528264048809325621028641428553339232632728095122446527164418014404084107253926087843180948643157294388484802351925208045185966064503396768498272895298166789044195604 (-14697359453507305398759/3875000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3276316129317720920801848816694864741069686142635303363264625267021175080594669093926781619045701912161270943450592205162142065155696533538414365218217648949595252597469911507168825948376942244264176056579615700296483484590550054510545942136508693 (-58490078058140078871501/15500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3312594269294676448184804370898708833916625529293049885063833495870585083521741194174407641049725581015088666985997275165071232648856456317975755335832562612891509085096962027571904107395458386096070858087620236271606936476091031023017124195488022 (-29568864706727074039689/7750000000000000000000:ℚ) true))

private theorem packedTree21OK : packedTree21.checkList model ((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false true).bisect 1 true false)=true := by
  decide +kernel

private def packedTree22 : ClippedChartTree 730 49 4 :=
  .leaf (decodeClippedLeaf 16 3280660835612438904258330040063040449689264668743138048655659625377318423404350642490918059393373877802530685557934693833678382347802579735534619071372048267777900241036093177491578054354871638567078230765179151078121354206586077027715727999127831 (-14641910187708062874483/3875000000000000000000:ℚ) true)

private theorem packedTree22OK : packedTree22.checkList model ((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false true).bisect 1 true true)=true := by
  decide +kernel

private def packedTree23 : ClippedChartTree 730 49 4 :=
  .split 1 true packedTree21 packedTree22

private theorem packedTree23OK : packedTree23.checkList model (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree21OK,packedTree22OK⟩

private def packedTree24 : ClippedChartTree 730 49 4 :=
  .split 0 false packedTree20 packedTree23

private theorem packedTree24OK : packedTree24.checkList model ((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree20OK,packedTree23OK⟩

private def packedTree25 : ClippedChartTree 730 49 4 :=
  .leaf (decodeClippedLeaf 16 3312135166082200597180586711888893984286851832739371962008276583594919402942638789888484491985581952877395960152803881035857322616867966207105310570188568119766810225894320203459384184531241769270520612675054950503626708005272733411161124496757016 (-59129534909363956401939/15500000000000000000000:ℚ) true)

private theorem packedTree25OK : packedTree25.checkList model ((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 true true)=true := by
  decide +kernel

private def packedTree26 : ClippedChartTree 730 49 4 :=
  .split 0 true packedTree24 packedTree25

private theorem packedTree26OK : packedTree26.checkList model (((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree24OK,packedTree25OK⟩

private def packedTree27 : ClippedChartTree 730 49 4 :=
  .split 2 true
  (.leaf (decodeClippedLeaf 16 3313833373914211647105164494806562191868536224720006481593236782369980415277568960139260819210898959257959690537752626578534505894377036843889658701724010917786376944532468587378561229008125857713923639277012637760682992079070426500259608971989267 (-59159851183828891890279/15500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3269529471112412576795365878697964755910308444495930827543156972513467759920198130838769669399275936033319691485136193416698524985665240133143142576888689164221263579067939509560545973741459610489247855352415644903323177280105355851466793894301971 (-5836892202231985627659/1550000000000000000000:ℚ) true))

private theorem packedTree27OK : packedTree27.checkList model ((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false true).bisect 0 false false)=true := by
  decide +kernel

private def packedTree28 : ClippedChartTree 730 49 4 :=
  .split 2 true
  (.leaf (decodeClippedLeaf 16 3296687694818110897385217318661389252139802457078622177483616786156948021686493717091601650296841271729465831527254468423334915386192351953617520024589886515288291001074534323367772665639894970316500554816689024915241093471797842716458024554197270 (-58853758910861650579773/15500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2996662807775299714861787011740329283213483433018923237347594434447553728601503290688309960168565511513985269225291305518112100520111683289095459691648328392033775885653466299455124993639133686497991286339599522902841552349859784958629110073544983 (-11797359395051843422083/3100000000000000000000:ℚ) true))

private theorem packedTree28OK : packedTree28.checkList model (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false true).bisect 0 false true).bisect 0 true false)=true := by
  decide +kernel

private def packedTree29 : ClippedChartTree 730 49 4 :=
  .leaf (decodeClippedLeaf 16 3129110932896024235914486506008197003151848924152260843862324232504038659291819575829938628079525963631861649816214292638076140617663449072522098047444572658416557089199949506341878073768341152911246797711035062348916051933293972500813358425813120 (-11805970645001782640871/3100000000000000000000:ℚ) true)

private theorem packedTree29OK : packedTree29.checkList model (((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false true).bisect 0 false true).bisect 0 true true).bisect 2 true false).bisect 0 false false)=true := by
  decide +kernel

private def packedTree30 : ClippedChartTree 730 49 4 :=
  .split 1 true
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 2801373152743811561746463399544147149035508805564009390822694953004274761897781024312133263181763677986540909028659905587827284510691725111961876143526716472403312849281835556346191312224397383821755804133465962399808640144033293879613479903154459 (-59145584629518400980501/15500000000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2513119681445789025986663502849338682011517014318836151810589752716882822580321179389016699817390597464247176029773906671838680682095883238592484013947126893186789537025157267031388446806953731114586224392033989701197274867752591981873877074845825 (-5884569299637217608717/1550000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2323968350450668064067122929971966341545206781870479760148884159449469522966814784777575804096974707411580195795510993555427363027995294906373033856549197964289878864343005848543660881821483255766085054634707839629221817177460734778924127210238235 (-11819937293741024987367/3100000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 2171546162049321323800275540112055477093064332017160937168602798430089945672044781582909794710515093459814524921206798237242204329378256468310803595703631172756737164082470337907195214834637477252982099350837907432271895875693006851207132349759773 (-585541388605004839299/155000000000000000000:ℚ) true))

private theorem packedTree30OK : packedTree30.checkList model (((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false true).bisect 0 false true).bisect 0 true true).bisect 2 true false).bisect 0 false true)=true := by
  decide +kernel

private def packedTree31 : ClippedChartTree 730 49 4 :=
  .split 0 false packedTree29 packedTree30

private theorem packedTree31OK : packedTree31.checkList model ((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false true).bisect 0 false true).bisect 0 true true).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree29OK,packedTree30OK⟩

private def packedTree32 : ClippedChartTree 730 49 4 :=
  .split 1 true
  (.split 2 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2962383639546982412293628705521370309931284366680223546818862167893702277168657122812925449987745891366958600996418139844721946466794866532236391642482630436799496570453265409593741510485162093518579304112555151064539170616831295285508857554636928 (-5854900018633460423469/1550000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2446623298217864911863207793820004067219821179354881516724898079223665920384890038412913728391925658923077274505677771403920899284691982791972883495172890558246521180767374599785765792294648388242601382631816596006190149699538842627187437448896641 (-59047125443130119690061/15500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2251274803168392663273506492075360022390658514596274727813864842741149890597539201618778352910288087078040770911005879976865252135577139803080338051159119348818040912584529360918348487652703430155603143476008057404134755146653946200943134698393881 (-58517003868237977497059/15500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1985027212080100281990932813181516389901878516431968426903254098368605693217484381562495625760991866351700490847862411799107246263003504542972067017351644308910491964198539322549763745825346714616177454703657749708771556631451529394668744416448793 (-57269245344409762031037/15500000000000000000000:ℚ) true))

private theorem packedTree32OK : packedTree32.checkList model ((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false true).bisect 0 false true).bisect 0 true true).bisect 2 true true)=true := by
  decide +kernel

private def packedTree33 : ClippedChartTree 730 49 4 :=
  .split 2 true packedTree31 packedTree32

private theorem packedTree33OK : packedTree33.checkList model (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false true).bisect 0 false true).bisect 0 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree31OK,packedTree32OK⟩

private def packedTree34 : ClippedChartTree 730 49 4 :=
  .split 0 true packedTree28 packedTree33

private theorem packedTree34OK : packedTree34.checkList model ((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false true).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree28OK,packedTree33OK⟩

private def packedTree35 : ClippedChartTree 730 49 4 :=
  .split 0 false packedTree27 packedTree34

private theorem packedTree35OK : packedTree35.checkList model (((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree27OK,packedTree34OK⟩

private def packedTree36 : ClippedChartTree 730 49 4 :=
  .split 2 false packedTree26 packedTree35

private theorem packedTree36OK : packedTree36.checkList model ((tailRatioRanges (1:ℚ)).bisect 1 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree26OK,packedTree35OK⟩

private def packedTree37 : ClippedChartTree 730 49 4 :=
  .split 2 true
  (.split 1 false
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3313939853769686798436143962611159143718978587621524602769056253045020244571025325549685542054831208639045066421042822076877108839531707157507424052735127134464644081096316290435604375257626806656764681594924372349213788801559592155388618297856270 (-59161750112181688986687/15500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3311863574728717602096831629408757406309771060735202990814038039880029441892827849431512964871045513254713350984966095355733196767673820359570950531605380090464690393019694488440073926781280127283285791327368233965792536901068187005822356456231041 (-59124684223459155029601/15500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3306944507550173904602672859948632874201466587116639734712135908174187149799382079658299095336282534439659395337836016677849155674395584720015415839275969864339744652488351495897041460948463460436361264809159923282416400982761260858718810976833809 (-59036867700907661207367/15500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3299190205844156446697588661436815023920358121922113671634792984180194845220795587321279834603821033963028199827566270993206046094792911349032473724139237954695112184942304853553945058348870866538795783689497135659769256132323504974267682686259473 (-5889843541689809168553/1550000000000000000000:ℚ) true))

private theorem packedTree37OK : packedTree37.checkList model ((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 true false)=true := by
  decide +kernel

private def packedTree38 : ClippedChartTree 730 49 4 :=
  .leaf (decodeClippedLeaf 16 3286370557392974330045631160340018615179349815726520051654545906194315030476598661268317804951332801804185945797343345137346514703961202269992114360410953964087009322537769159689092930236100248097790761684098169085054157761777282696690799761195138 (-58669573588244405999769/15500000000000000000000:ℚ) true)

private theorem packedTree38OK : packedTree38.checkList model ((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 true true)=true := by
  decide +kernel

private def packedTree39 : ClippedChartTree 730 49 4 :=
  .split 0 true packedTree37 packedTree38

private theorem packedTree39OK : packedTree39.checkList model (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false false).bisect 2 false false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree37OK,packedTree38OK⟩

private def packedTree40 : ClippedChartTree 730 49 4 :=
  .leaf (decodeClippedLeaf 16 3261493549984331197807600605525632539327167868652652386842981471674925372366935911263887903905883019116660930991712136888601771448634874556982540639452948390087863006376308689677685681749123226799905200406206598828933839621926159416657306995675411 (-7330813295166802020999/1937500000000000000000:ℚ) true)

private theorem packedTree40OK : packedTree40.checkList model (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false false).bisect 2 false false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree41 : ClippedChartTree 730 49 4 :=
  .split 1 true packedTree39 packedTree40

private theorem packedTree41OK : packedTree41.checkList model ((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false false).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree39OK,packedTree40OK⟩

private def packedTree42 : ClippedChartTree 730 49 4 :=
  .split 2 true
  (.split 0 true
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 3313446629077104496075838259326442036107868812781144343868719145229072294213931365127551514574256970241617647004923652358296248795176589769153217351295369102705101540398451296034594944771001601020429534804703582631291329474023262981040044597858577 (-59152946422336535240079/15500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3302111707808356541023157320199638452145491616129447390592867660995508062742757982893455036572383729592290993580104909306612990336220549700304900029785586744024608728504712110397299389355563026307395488062756187172200529720366795215030411126657297 (-14737647486680479657287/3875000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3263894634259589758196950060297009182986788769928668398890621932230592978407199987676553329475387795987349588793834415465362497817291281476140660042822734058277534157724261448727969010767427624474539995703832531024856231347774869321115178642014338 (-58994247816295778879949/15500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3100578837747838834533027449034036821050101152989677152868911634204651450928754759944530713795399216720668716852237549142548764708231144377644387802807477884348483351208084106098368385517342833746928739874118407083715852936237135447172514826440979 (-59143490130612033752769/15500000000000000000000:ℚ) true))

private theorem packedTree42OK : packedTree42.checkList model (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false false).bisect 2 false true).bisect 1 true false)=true := by
  decide +kernel

private def packedTree43 : ClippedChartTree 730 49 4 :=
  .split 2 true
  (.leaf (decodeClippedLeaf 16 3197064511699914039502242272884360663854536351740341568785496384883530084517343327865726052724972812140292415384963155031062119691354295077975262771629298354528243256120960951298840455043130092939555921114647455015006748111251738796851812241002771 (-29346283124072622221703/7750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2618773276163651886150562587162390568811408918331375082343504329149125281288199639804306926891673607600209615447682570511925535657361816074008579547846280774333408450998405666152148072633113340020221781564222373568510631532395021961170263881568531 (-29545429118844617546277/7750000000000000000000:ℚ) true))

private theorem packedTree43OK : packedTree43.checkList model (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false false).bisect 2 false true).bisect 1 true true)=true := by
  decide +kernel

private def packedTree44 : ClippedChartTree 730 49 4 :=
  .split 1 true packedTree42 packedTree43

private theorem packedTree44OK : packedTree44.checkList model ((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false false).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree42OK,packedTree43OK⟩

private def packedTree45 : ClippedChartTree 730 49 4 :=
  .split 2 false packedTree41 packedTree44

private theorem packedTree45OK : packedTree45.checkList model (((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree41OK,packedTree44OK⟩

private def packedTree46 : ClippedChartTree 730 49 4 :=
  .split 1 true
  (.leaf (decodeClippedLeaf 16 3311610919494346594774169452884815599131937860893519867692534501326276176340938417098741540304376212064401115184210231315046706562793122924330747372499904077826857778946021113057373402117774991302639457879369795746232119125849739574654956391125268 (-59120175006480499783317/15500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3299919676204340762979933521283654827757867374239907553218718278752987427104039797350302120086915684215288073963061683420171167671548999105348589010183182227186070912953257641320341713796334738973640384197799494259325597387665617877328133198729509 (-11782291496314711816467/3100000000000000000000:ℚ) true))

private theorem packedTree46OK : packedTree46.checkList model ((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 0 false false)=true := by
  decide +kernel

private def packedTree47 : ClippedChartTree 730 49 4 :=
  .split 1 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3293604024659148756068011748468250161507162029160184704003173570111211412638931733659209575444515161303676942241969769718859508664558395645996187830479873729260080709483167543994519709643724989955530311816092661540810425456690431977669511726039169 (-58798708112585335795581/15500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2537901617554900607091605272429177751731335310553279030159707082866929542314413280033166648583263463233487634631793100174848244988639080237697249010639863012303050869717169588880218277966948103758024496560740780355621852284028613452489751737569557 (-59078663264299602428187/15500000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3198075341012848535225851110307191039295623210833644746657803219031103730407347239819034880294344971735860051767522840404510167505246804371746179088798299068517325117073239444876812834889631976476532012701258454873309024383746352956752054658154625 (-58453265062955190408201/15500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2933065786619903763389831010673516983522007978473633026822215082584788886775221373288177905229377240828634993581706054305769459496202813864600805347099095751493381302547433846581071821194958497164926905581962209532117873548538210844716232583172373 (-58882551718198664900139/15500000000000000000000:ℚ) true)))

private theorem packedTree47OK : packedTree47.checkList model ((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 0 false true)=true := by
  decide +kernel

private def packedTree48 : ClippedChartTree 730 49 4 :=
  .split 0 false packedTree46 packedTree47

private theorem packedTree48OK : packedTree48.checkList model (((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree46OK,packedTree47OK⟩

private def packedTree49 : ClippedChartTree 730 49 4 :=
  .split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3129240490332700425620957318703789757864581846049181213381181579062148733458024428292866177825752253283029806371180275992659658169013120811636810884710991824474346815089592945372521495179251095550406601500228388658104870837200391172729325079777575 (-3697658080481991559407/968750000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2505327637736204164475519539199212558615598320594468622316398724554123484753170935015873714047783598109224153901366664806641457364031179097236997108780916246629954771070099163668074033559847360931862566038719895127103920494362437574651448292008067 (-29559073919043808368639/7750000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2884337057162466973372201814343954998857455372583282759967501132355779089998939472872693240289754536832379554716177122136168993258744242412974831481601475097291880059054514094871143789525053522631189822791234228432926261301709076344136933005730082 (-7395213879458276799969/1937500000000000000000:ℚ) true))

private theorem packedTree49OK : packedTree49.checkList model ((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false true).bisect 0 true false)=true := by
  decide +kernel

private def packedTree50 : ClippedChartTree 730 49 4 :=
  .split 2 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3204795214886103026048824597956675465358803681418086221318308972958703842445643779010294066136840496040750915352663649949929888317817383889046639252405961969061857710097240070161414299846064143841551944797510319212040980567030004985743114134872362 (-58419297819544048166619/15500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2466337647545713631247425753559719728747117582307687205331351640526785516093983111670616738600197273510856880409197400222669146810007019324789991958925213225648488945914497422359540697215853800490429772286331506286618565069481004119310424172355870 (-147126645918748546413/38750000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2846691453288143771463406144835119195751289054986211280712999039603985991665992634733003865903337044517579137743944520001879721448030079835209198758307866318988234069144186136184543283062598231089889226931330868044232570440628212398050646916878634 (-58902266024814459216729/15500000000000000000000:ℚ) true))

private theorem packedTree50OK : packedTree50.checkList model ((((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false true).bisect 0 true true).bisect 1 true false).bisect 0 false false)=true := by
  decide +kernel

private def packedTree51 : ClippedChartTree 730 49 4 :=
  .split 2 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1983141752858408639865886436746151808455267133770520610444202246948094717464121629899286635131120714136890144796958157049967421688503423251184119438863156542365712022138352628601360759781216112629077040223471521234907289847328654505867514983149855 (-14752930778885836745481/3875000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1428304085977889842497352296669088476190655628875769727194357453340924781434694906179788620062692071215990455547318995308909127858109352579326826208635009621725723762452074364897453646674617876677378391763971555166766905001984884139682683681394988 (-29342112042895457431821/7750000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2095255715872202988354879646646209071804581273433197628777152098751471146810891064448715269823073863039933448566257494790617146335260983276570135893165943040863733950727547551567654051737290876429060949895722399102911911417858506508707081963954307 (-59132454081804776349981/15500000000000000000000:ℚ) true))

private theorem packedTree51OK : packedTree51.checkList model ((((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false true).bisect 0 true true).bisect 1 true false).bisect 0 false true)=true := by
  decide +kernel

private def packedTree52 : ClippedChartTree 730 49 4 :=
  .split 0 false packedTree50 packedTree51

private theorem packedTree52OK : packedTree52.checkList model (((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false true).bisect 0 true true).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree50OK,packedTree51OK⟩

private def packedTree53 : ClippedChartTree 730 49 4 :=
  .split 0 false
  (.leaf (decodeClippedLeaf 16 2952853197590268950326480141874630724385761411932644957963810544004279257883281219012471670024859921911552817994454764769290867208218312138763062927252007558299460863194729643435640448750172143263589011707220155810228108935325393448448404783386752 (-5881589439869265359511/1550000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2634158234792433605170481177756564247492348711696236824288536489848545503414036086125452780088585834539159780543338596059247451256783099260195164425999206569383018821744422947338889855897332580898907766482843950654907235816759364315375337140703363 (-29415431817403811601891/7750000000000000000000:ℚ) true))

private theorem packedTree53OK : packedTree53.checkList model (((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false true).bisect 0 true true).bisect 1 true true)=true := by
  decide +kernel

private def packedTree54 : ClippedChartTree 730 49 4 :=
  .split 1 true packedTree52 packedTree53

private theorem packedTree54OK : packedTree54.checkList model ((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false true).bisect 0 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree52OK,packedTree53OK⟩

private def packedTree55 : ClippedChartTree 730 49 4 :=
  .split 0 true packedTree49 packedTree54

private theorem packedTree55OK : packedTree55.checkList model (((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree49OK,packedTree54OK⟩

private def packedTree56 : ClippedChartTree 730 49 4 :=
  .split 2 false packedTree48 packedTree55

private theorem packedTree56OK : packedTree56.checkList model ((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 2 true false).bisect 1 true false).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree48OK,packedTree55OK⟩

private def packedTree57 : ClippedChartTree 730 49 4 :=
  .leaf (decodeClippedLeaf 16 3230943234405219297050476206763734551891680919578482382094345491835309006414766148003253340442797273726289872816849655904798210505299397170945687415534841118511449495651429952576049041394429403440853816889906782761563026014385442719267205528703258 (-29471729421189250494273/7750000000000000000000:ℚ) true)

private theorem packedTree57OK : packedTree57.checkList model ((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 2 true false).bisect 1 true false).bisect 0 true true).bisect 2 false false).bisect 0 false false)=true := by
  decide +kernel

private def packedTree58 : ClippedChartTree 730 49 4 :=
  .split 1 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3082430742497638215429807973849136392731985005103262642460498878585679683771519626203001147531956422425944852899893459024097743932954643996095246933989519256268902111436822093541267152207269039101290175690762550969044142491816046664136901684781185 (-58896226350599965720611/15500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1020786300157926841726899938219918678634359967515297438476625550066375730146227528554031938613016727457457844218125236762143184870993835252847694612273304207870819563053347205488279111126064208798907262332913326529140810277088383778479683360313627 (-11819214861706674607713/3100000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2959686922600578187312286219196387890102936144991591617804902838594442975772998210816453121568434640931722878493450608849827580792721310133593481598770446178142878322348411266655734087227195733963651316902111015494007028482916674709451971314864257 (-58847817582399300475527/15500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1599055239520929005552110977286631355589530264030023757115204127196020239733693121077294026165998364215783257638014552923847586676924883218882108539122548241660522941160961177687791038950669538826002861619705252419265233934301212602497719085297947 (-59010107651849520347139/15500000000000000000000:ℚ) true)))

private theorem packedTree58OK : packedTree58.checkList model ((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 2 true false).bisect 1 true false).bisect 0 true true).bisect 2 false false).bisect 0 false true)=true := by
  decide +kernel

private def packedTree59 : ClippedChartTree 730 49 4 :=
  .split 0 false packedTree57 packedTree58

private theorem packedTree59OK : packedTree59.checkList model (((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 2 true false).bisect 1 true false).bisect 0 true true).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree57OK,packedTree58OK⟩

private def packedTree60 : ClippedChartTree 730 49 4 :=
  .split 0 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2620403605692491075821717146831966773904644556589167317367172020531837669011752673747699432834195880870400125502047346058566024036172188893138775722982451046467904126082133638708518258425278556638215842983918147675780587968532488548729181439701293 (-58850484861666850232811/15500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2112997583180625479201494046994233011931598763850199901597390479609446124558944366722491075764262918412532911999320569243344186796396205646478201409032653196631702989861136328466062790104334750502244272680482426241895160351238912581187081062158637 (-58924794356244056778861/15500000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1786238256005643547805454861873609803649645213629894861217698628160006824599108333386466643407866930536254129173174698795653171187503621886557231175881970105475276433609674311920701413693699229980037906659524725002117153161887514400090974235132206 (-92264310002098478577/24218750000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1018640059059275234182547441911196179825746828300891110844543683800133653892538556746642036854866211922074147844767862894680342910417127314872797338835789695528502596376787401978646929149195137135396356357534705331586845886010222098517601051570478 (-14698150038899555777829/3875000000000000000000:ℚ) true)))

private theorem packedTree60OK : packedTree60.checkList model ((((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 2 true false).bisect 1 true false).bisect 0 true true).bisect 2 false true).bisect 0 true false).bisect 1 true false).bisect 2 true false)=true := by
  decide +kernel

private def packedTree61 : ClippedChartTree 730 49 4 :=
  .split 0 false
  (.leaf (decodeClippedLeaf 16 2276103024674564320064646316355908912466360164588818276805630553596718058899258949394352234774529178841510657585323636240646250801917253973669941088091930796181013044141697149220285710193763599334749018587441801941714801672208177519422966883438893 (-3695236279655753316867/968750000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 1696959715872119347001995402964115616493091469682858394740445824275247052965549970647268037238635552114533317793356429438484985971492346313419529856783216205745190875675727389026457560006752010709499309792690791409770646785104118512853670621827374 (-2957664524155811654859/775000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1213059824723518130870034837352651606600783849301527608237137526852008337016728437465490259472502400019666376214079199117595775769685850023734736160225155723803221939667085348352476551680879925593906655068197340210277800757274219147527459923743022 (-58893750599009151146367/15500000000000000000000:ℚ) true)))

private theorem packedTree61OK : packedTree61.checkList model ((((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 2 true false).bisect 1 true false).bisect 0 true true).bisect 2 false true).bisect 0 true false).bisect 1 true false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree62 : ClippedChartTree 730 49 4 :=
  .split 2 true packedTree60 packedTree61

private theorem packedTree62OK : packedTree62.checkList model (((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 2 true false).bisect 1 true false).bisect 0 true true).bisect 2 false true).bisect 0 true false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree60OK,packedTree61OK⟩

private def packedTree63 : ClippedChartTree 730 49 4 :=
  .split 0 false
  (.leaf (decodeClippedLeaf 16 2360550067412839550162404728802157633322597205068915591328347456503639430783829998361815521221600796213235932360737539665879910478786860700890122578568908342372814035492876140914909603200804234731137923222793761295794135277316717188090858624799021 (-14765869530149759037717/3875000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2396350767137628739676978553419500171746874688761880834624995262972340040821538574123320739440598847167052521266329172323299703564307125705493398604750965735685308487500237351070009518426642201581508367903232788522075170591363231190708573127647535 (-58809221303356912870317/15500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1509096900525358769826341302808046369867401150735270387780940071499640329381975458133707708821490943014467486310395446821225406567421283573198407745944047668655981640576102109112277257191544258447970235488756061104351167390010390138483713825931567 (-14624939107083619793619/3875000000000000000000:ℚ) true)))

private theorem packedTree63OK : packedTree63.checkList model (((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 2 true false).bisect 1 true false).bisect 0 true true).bisect 2 false true).bisect 0 true false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree64 : ClippedChartTree 730 49 4 :=
  .split 1 true packedTree62 packedTree63

private theorem packedTree64OK : packedTree64.checkList model ((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 2 true false).bisect 1 true false).bisect 0 true true).bisect 2 false true).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree62OK,packedTree63OK⟩

private def packedTree65 : ClippedChartTree 730 49 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 1400858590666018923350451815614682450239036664797111537968880105718703760084672796298453629356704583393243264787116520145508782053070820924371317848028028684110684692982850867645443343236791369485775613520259937344756610036485542000197226843074849 (-5914016003992114593909/1550000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 568873473323272087566557628133447342632180441676072757583117256899205288067838456085686675987987952916942880828346845724130411225983823301829860942721366908368151640023713045002842265828049574556142844216304440729119920534163445862333466331173153 (-1176188314247927154099/310000000000000000000:ℚ) true))

private theorem packedTree65OK : packedTree65.checkList model ((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 2 true false).bisect 1 true false).bisect 0 true true).bisect 2 false true).bisect 0 true true)=true := by
  decide +kernel

private def packedTree66 : ClippedChartTree 730 49 4 :=
  .split 0 true packedTree64 packedTree65

private theorem packedTree66OK : packedTree66.checkList model (((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 2 true false).bisect 1 true false).bisect 0 true true).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree64OK,packedTree65OK⟩

private def packedTree67 : ClippedChartTree 730 49 4 :=
  .split 2 false packedTree59 packedTree66

private theorem packedTree67OK : packedTree67.checkList model ((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 2 true false).bisect 1 true false).bisect 0 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree59OK,packedTree66OK⟩

private def packedTree68 : ClippedChartTree 730 49 4 :=
  .split 0 true packedTree56 packedTree67

private theorem packedTree68OK : packedTree68.checkList model (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 2 true false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree56OK,packedTree67OK⟩

private def packedTree69 : ClippedChartTree 730 49 4 :=
  .split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3131666970366052855212251503942767724120292049803592474806300349833309239709220168823229610592240778688666039496801609628522798262177948880902655598560441164701032004366046224514824847909296413964838868817599727153902442505508542765542905911726359 (-29257940279669147935797/7750000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2967600787808220290525442169350346427301658874361418602035470688893785013467789300757555381674981743121775465466503416996491225771893975705741450962356761437567704236408034041511627620710618759434250199048506942475407849219776094975592862734373157 (-29367170412715768267173/7750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1381708548106484168028387650490324601058416712749068532168924487269924382656818617741969430040054709078584577129085124009375253387614832058185990317673780272685375691655531821792776876184785148433564545748841231808264256735802113825046041048142118 (-29547073598631422481957/7750000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 2295786716764180069397632401500155537502993155956401245544577982187007117986975052741282893204814778070282813008701558065739503916245313835250740577442658239134637651602794332026183976401574365381646194610361443697562791968579136271585579165323394 (-58912878421647562771167/15500000000000000000000:ℚ) true))

private theorem packedTree69OK : packedTree69.checkList model ((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 2 true false).bisect 1 true true).bisect 0 true false)=true := by
  decide +kernel

private def packedTree70 : ClippedChartTree 730 49 4 :=
  .split 2 false
  (.split 1 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2834026575703211883424418428462625270469894407980583180084491147156786505052539446388650997984670738160464917903024419580788122644678960201868107756577474972230576971440753658982099249052766207031506350888554672376928893299141634633776832577032480 (-59160954457521990665373/15500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2463888376447405298528806000234651770065842454915962228112071317980337997945255720289764360149652440431655654093034119613920680483803892540481056903477073499954691275992545186907526379945207638906917332675843968568437140471154408650496463488385153 (-11728676898909520087677/3100000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2434851778285351444111225525970837767153064707928390607494516486573379671679010648169426858230980697436011129500778928157446939879174534016789756964655331082348509699481818286864577246775278878330496137575224698237205438514400466018894490381078809 (-58601433107261740934163/15500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1848409077433413820039056186744764003851859157576884967069743918598322352697081256182975465002509690467342018389814103375935396238525389870424482176864227918693551040102846704028640303092805696490675294195584058827372578789925360683828730785190169 (-368597161941282970749/96875000000000000000:ℚ) true))

private theorem packedTree70OK : packedTree70.checkList model ((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 2 true false).bisect 1 true true).bisect 0 true true)=true := by
  decide +kernel

private def packedTree71 : ClippedChartTree 730 49 4 :=
  .split 0 true packedTree69 packedTree70

private theorem packedTree71OK : packedTree71.checkList model (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 2 true false).bisect 1 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree69OK,packedTree70OK⟩

private def packedTree72 : ClippedChartTree 730 49 4 :=
  .split 1 true packedTree68 packedTree71

private theorem packedTree72OK : packedTree72.checkList model ((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree68OK,packedTree71OK⟩

private def packedTree73 : ClippedChartTree 730 49 4 :=
  .split 2 false
  (.leaf (decodeClippedLeaf 16 2575200510725645417169292615978649518839049828415208071917383328652966360928359817113680626519640359602969212653795508383039262775083362926596943041352744422405812969861064899293496868984655359705409785496810211128353388338476918710458164774899990 (-29559043994680172336121/7750000000000000000000:ℚ) true))
  (.split 1 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2448656157024226608663512970306339478809882871881987118690486961075039469047130498785590622308115103605332739309374663487830134769029040241471401729059899565004649723881849932706789518486839309199894576128108375378381579219090083749095438164705410 (-29534963324252720031051/7750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2419400035324515203676083257539506363632492144966638746452768258952148874888020109836493245599246598410595511420745012322923107642055509912629112206250645969226179034127988106385266792477701991977753893556373531567204869247619696148778940471447843 (-58979922601806402815997/15500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2392209617611633639348597607786899494028822468548755239472329725356719083462114956355160981724900051721024720522320310729185373175409579089404144628314611715610059920434798144360593163770025816073677156964817031546479491085347808908909526565540118 (-2940403625915876861133/775000000000000000000:ℚ) true)))

private theorem packedTree73OK : packedTree73.checkList model ((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 2 true true).bisect 0 true false).bisect 1 true false)=true := by
  decide +kernel

private def packedTree74 : ClippedChartTree 730 49 4 :=
  .leaf (decodeClippedLeaf 16 2147186264369334303250895467697194891271115268642679605993972353470419965353205251093513149513546297846457170781556044980373869832866086197213280529427265258845050262729955323744665806579300060224114398829332006782652790097758081744292156634132610 (-58762521610173563793081/15500000000000000000000:ℚ) true)

private theorem packedTree74OK : packedTree74.checkList model ((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 2 true true).bisect 0 true false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree75 : ClippedChartTree 730 49 4 :=
  .split 1 true packedTree73 packedTree74

private theorem packedTree75OK : packedTree75.checkList model (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 2 true true).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree73OK,packedTree74OK⟩

private def packedTree76 : ClippedChartTree 730 49 4 :=
  .leaf (decodeClippedLeaf 16 1969948903974436093618829060529018564267730920068975239090274590156819391956485809747805976779665698413147467940903541576817536319707292020802607086501767608372465603829998798816126790546593960095154100349440230924543863365767015869203082434335001 (-2362678325589135208797/620000000000000000000:ℚ) true)

private theorem packedTree76OK : packedTree76.checkList model (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 2 true true).bisect 0 true true)=true := by
  decide +kernel

private def packedTree77 : ClippedChartTree 730 49 4 :=
  .split 0 true packedTree75 packedTree76

private theorem packedTree77OK : packedTree77.checkList model ((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 2 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree75OK,packedTree76OK⟩

private def packedTree78 : ClippedChartTree 730 49 4 :=
  .split 2 true packedTree72 packedTree77

private theorem packedTree78OK : packedTree78.checkList model (((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree72OK,packedTree77OK⟩

private def packedTree79 : ClippedChartTree 730 49 4 :=
  .split 0 false packedTree45 packedTree78

private theorem packedTree79OK : packedTree79.checkList model ((tailRatioRanges (1:ℚ)).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree45OK,packedTree78OK⟩

private def packedTree80 : ClippedChartTree 730 49 4 :=
  .split 1 false packedTree36 packedTree79

private theorem packedTree80OK : packedTree80.checkList model (tailRatioRanges (1:ℚ))=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree36OK,packedTree79OK⟩

private theorem tree_checked : tree.check model (tailRatioRanges (1:ℚ))=true := by
  rw [show tree=packedTree80 from rfl]
  apply ClippedChartTree.check_of_checkList
  exact packedTree80OK

private theorem numeric310Positive0TailsG0S1Grouped4Support16Direct (p : ℝ) (hL : (25/8 : ℝ)≤p) (hU : p≤(63/20 : ℝ)) (X : Matrix3)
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




private theorem physical310Positive0TailsG0S1Grouped4Support16Direct (p K : ℝ) (hL : (25/8 : ℝ)≤p) (hU : p≤(63/20 : ℝ)) (X : Matrix3)
    (ordered : OrderedChart p (model.core.parameters.k:ℝ) (model.core.parameters.A:ℝ)
      (model.core.parameters.d:ℝ) X model.core.orders model.core.signs)
    (failure : tripleDeficit p K X<0) (cut : SmallRowCutAt p K)
    (hEscape : (1/4 : ℝ)*pair X 0 0≤pair X 0 1) : False := by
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
  apply numeric310Positive0TailsG0S1Grouped4Support16Direct p hL hU X chart mainPos ?_ (RatioRanges.start_contains chart)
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

theorem solution (p K : ℝ) (hL : (25/8 : ℝ)≤p) (hU : p≤(63/20 : ℝ)) (X : Matrix3)
    (ordered : OrderedChart p ((3522239/3100000:ℚ):ℝ) ((36981639/15500000:ℚ):ℝ)
      ((877/1250:ℚ):ℝ) X ![![0,1,2],![1,0,2],![2,0,1]] (fun _ _ => true))
    (failure : tripleDeficit p K X<0) (cut : SmallRowCutAt p K)
    (hEscape : (1/4 : ℝ)*pair X 0 0≤pair X 0 1) : False :=
  HlawkaSchatten.MiddlePrimal.physical310Positive0TailsG0S1Grouped4Support16Direct p K hL hU X ordered failure cut hEscape

#print axioms solution
