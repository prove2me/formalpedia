-- Prove2me | solution 1 for Hlawka310.collision_cases_Split37S1
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-12-03T17:07:53.822702+00:00
-- url     : https://prove2.me/submissions/ea32ed9d-941a-4d2d-a7d3-106531caf97e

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
open HlawkaSchatten.Threshold

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false

private def SupportCertificate.PackedValid {n : ℕ} (s : SupportCertificate n) : Prop :=
  (∀ i, |s.weights i| ≤ 1 ∧
    (s.weights i ≠ 0 → (s.cells i).Valid |s.weights i| ∧ (s.cells i).base.shift ≤ 0)) ∧
  (List.ofFn s.powers).sum ≤ 1

instance instPackedSupportValid {n : ℕ} (s : SupportCertificate n) :
    Decidable s.PackedValid := by
  unfold SupportCertificate.PackedValid
  infer_instance

private theorem packedSupportCertificate_valid_of_packed {n : ℕ} {grid : PowerGrid n} {hn : 0 < n}
    {q : ℚ} {coefficients : Fin 3 → ℤ}
    (h : (packedSupportCertificate grid hn q coefficients).PackedValid) :
    (packedSupportCertificate grid hn q coefficients).Valid grid q := by
  let s := packedSupportCertificate grid hn q coefficients
  refine ⟨fun i => ⟨(h.1 i).1, ?_⟩, ?_⟩
  · by_cases hz : s.weights i = 0
    · refine Or.inl ⟨hz, ?_⟩
      change (if s.weights i = 0 then 0 else supportPowerUpper grid (s.cells i) q) = 0
      rw [if_pos hz]
    · have checked := (h.1 i).2 hz
      refine Or.inr ⟨checked.1, checked.2, ?_⟩
      change supportPowerUpper grid (s.cells i) q ≤
        (if s.weights i = 0 then 0 else supportPowerUpper grid (s.cells i) q)
      rw [if_neg hz]
  · simpa only [List.sum_ofFn] using h.2

private theorem decodeChartSupport_valid_of_packed {n : ℕ} {grid : PowerGrid n} {hn : 0 < n}
    {q : ℚ} {word index : ℕ}
    (h : (decodeChartSupport grid hn q word index).witness.PackedValid) :
    (decodeChartSupport grid hn q word index).witness.Valid grid q := by
  exact packedSupportCertificate_valid_of_packed h


end HlawkaSchatten.MiddlePrimal
end

section

open HlawkaSchatten.Threshold

namespace HlawkaSchatten.MiddlePrimal

set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 20000000

private def gridExponents310SharedP249D80N128 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10115319803727, 10115319803730), (10231063560610, 10231063560613), (10347229550057, 10347229550060),
  (10463816071566, 10463816071569), (10580821444338, 10580821444341), (10698244006902, 10698244006905), (10816082116750, 10816082116753),
  (10934334149981, 10934334149984), (11052998500953, 11052998500956), (11172073581951, 11172073581954), (11291557822852, 11291557822855),
  (11411449670808, 11411449670811), (11531747589936, 11531747589939), (11652450061005, 11652450061008), (11773555581151, 11773555581154),
  (11895062663576, 11895062663579), (12016969837274, 12016969837277), (12139275646751, 12139275646754), (12261978651757, 12261978651760),
  (12385077427024, 12385077427027), (12508570562010, 12508570562013), (12632456660648, 12632456660651), (12756734341103, 12756734341106),
  (12881402235532, 12881402235535), (13006458989852, 13006458989855), (13131903263512, 13131903263515), (13257733729272, 13257733729275),
  (13383949072982, 13383949072985), (13510547993376, 13510547993379), (13637529201857, 13637529201860), (13764891422299, 13764891422302),
  (13892633390848, 13892633390851), (14020753855726, 14020753855729), (14149251577042, 14149251577045), (14278125326608, 14278125326611),
  (14407373887755, 14407373887758), (14536996055155, 14536996055158), (14666990634651, 14666990634654), (14797356443081, 14797356443084),
  (14928092308118, 14928092308121), (15059197068099, 15059197068102), (15190669571874, 15190669571877), (15322508678641, 15322508678644),
  (15454713257799, 15454713257802), (15587282188797, 15587282188800), (15720214360984, 15720214360987), (15853508673468, 15853508673471),
  (15987164034973, 15987164034976), (16121179363703, 16121179363706), (16255553587204, 16255553587207), (16390285642232, 16390285642235),
  (16525374474626, 16525374474629), (16660819039173, 16660819039176), (16796618299492, 16796618299495), (16932771227903, 16932771227906),
  (17069276805313, 17069276805316), (17206134021094, 17206134021097), (17343341872969, 17343341872972), (17480899366897, 17480899366900),
  (17618805516965, 17618805516968), (17757059345273, 17757059345276), (17895659881833, 17895659881836), (18034606164457, 18034606164460),
  (18173897238661, 18173897238664), (18313532157556, 18313532157559), (18453509981757, 18453509981760), (18593829779275, 18593829779278),
  (18734490625431, 18734490625434), (18875491602753, 18875491602756), (19016831800891, 19016831800894), (19158510316520, 19158510316523),
  (19300526253254, 19300526253257), (19442878721559, 19442878721562), (19585566838662, 19585566838665), (19728589728473, 19728589728476),
  (19871946521495, 19871946521498), (20015636354748, 20015636354751), (20159658371686, 20159658371689), (20304011722115, 20304011722118),
  (20448695562123, 20448695562126), (20593709053995, 20593709053998), (20739051366145, 20739051366148), (20884721673037, 20884721673040),
  (21030719155117, 21030719155120), (21177042998737, 21177042998740), (21323692396088, 21323692396091), (21470666545132, 21470666545135),
  (21617964649529, 21617964649532), (21765585918576, 21765585918579), (21913529567139, 21913529567142), (22061794815586, 22061794815589),
  (22210380889727, 22210380889730), (22359287020751, 22359287020754), (22508512445162, 22508512445165), (22658056404721, 22658056404724),
  (22807918146385, 22807918146388), (22958096922249, 22958096922252), (23108591989487, 23108591989490), (23259402610297, 23259402610300),
  (23410528051844, 23410528051847), (23561967586206, 23561967586209), (23713720490315, 23713720490318), (23865786045913, 23865786045916),
  (24018163539489, 24018163539492), (24170852262234, 24170852262237), (24323851509988, 24323851509991), (24477160583188, 24477160583191),
  (24630778786824, 24630778786827), (24784705430381, 24784705430384), (24938939827801, 24938939827804), (25093481297429, 25093481297432),
  (25248329161969, 25248329161972), (25403482748438, 25403482748441), (25558941388118, 25558941388121), (25714704416516, 25714704416519),
  (25870771173317, 25870771173320), (26027141002343, 26027141002346), (26183813251505, 26183813251508), (26340787272768, 26340787272771),
  (26498062422105, 26498062422108), (26655638059457, 26655638059460), (26813513548694, 26813513548697), (26971688257573, 26971688257576),
  (27130161557700, 27130161557703), (27288932824494, 27288932824497), (27448001437143, 27448001437146), (27607366778571, 27607366778574),
  (27767028235401, 27767028235404)
]

private def supportGrid310SharedP249D80N128 : PowerGrid 128 := ⟨fun i => gridExponents310SharedP249D80N128[i.val]!⟩

private theorem supportGridValid310SharedP249D80N128 : supportGrid310SharedP249D80N128.Valid (249/169:ℚ) (249/169:ℚ) := by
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

private def supportWords : Array ℕ := #[152451104470922276694448762404570921519588311910194390637876504486010804990723916107780555066579557793330990133597223853891316727673183046173293469402958238690603043302469343017418201455070443442584510161726638343168425884301811907927176698895138536173916255316031078521519897281486207248761059035240943360054387479227228640148784560255128835209760733064606894952457593521045931462804170095286095991178204349991134,
  619655401966328312786867523502476984673731885591716456185750303493772592230924455288284463342989351113737407815709907747414444736040057757786739991934263454917955977899233286558846209710385179675476547950725802713114865884458006401630085636166617231732790814903232323559798687205519971987587789448175397161494611843839598400839067694298296426363305819538855552974495602351096258455733950722422656815046077807577000,
  33743952035858487117411186604766676633190629963063228278023937900590711973535259371773639098789088482740887395260349588220531652759940753235502015512363818213420567446184498645911927040091697760815180524566771160548428804795362361608155429282160351643974201434688240039977322861078698193174595879971341440757530583819468000794622300469661293960694863543703067389204174903183478143087945100106851078120831633662146,
  615952909032852813959309898579060160995758712052393507948665628203317569817602384930073783704871942669220473119549049886158392387604584219854706817671555321951261556355839420297923441698931714958139859720854444395032511128438708164192475581367348331158658082783853831870290752733264216754813633853024635523607339892958904038934137916135459283051718886348553145025234503580468516314535886944045146817993098514095261,
  44097033593550802540237107512110946911987125086764267984120971166509040919028094816492973670426145645213097324085060216418939618809601882600210793397882264852726468727954709559843070873936978974327641048768479711258680829513874863868030089533430548782233162695972141435926569348451362917916306318801827611658340215843740072289383656054658292793334253152853259600569199345716434805917520557384193971523872196007514,
  643698037763051103343522320526438548575222575911692146106843674380061293985969590580558791640378240938989549045795650092296197306121558772892172008727942643303614435135562437298602353271147040158994812104032792278958776010370004240585558896378325457907647546998273381049718037874000836311657484930438007042832960588938512603347913922755204709839406190881530722618259237935704672564690948800861678260648872925701851,
  654187264598191894770406998959173201855524289453106199593073828476066443689060970790988531152894070618451768491546122514468243872697260890384990472922060610008280861942241500049493678167189798340042918558273417923064137196339634842149393430824931956694883641100380137330513096685554611491741322052561485671832676152729909858139172922446388660064111233743165479333887854058860867921088278214324531251092090747586064,
  621142204033632079303954692015559026507755589163982210092884681214405132481135250056879311455822760714123091194690136887094829956776916213822564866499481116331466327002009932370668030835891864456943702886789030787487356546498072651556686552784685153145792885540680756276939544213183326815955062222626891269327981778029272981474087244182776579529814274042986539850020297352614788711450150797034674281246679405156800,
  648734672641189567171174730833467511798973834559372436093181516576162993255556941814333305725308177412002793352538047212826389121962840310419322084535960262977370172102938691360459556702446554473694873066494149778110013169062245370813078544459605768563720871913421762640432368611481308956011877633963511468334038346547530835430094373371510255844358168148128026220772462079448393949864257166871110516255348155228998,
  763230823694850250226147548838559363587690206943194041321067349779542975259007144921708500487111986720600407848671642157095158106473882744947043604137734062847456691088054840119295278944337443490578344210126884804237946839534773389268919807929969384975070727575741020008310440672195706045716687774462697557569083790004428923686723750347549376824897586154747818834378905812877719724344742579892774598823019070093717,
  186362962242646605483678713650646237582979431826134485759662953347537972264596082067016966498429348942555349258697765598586568220162999635884782047606914319726662228754460943322288276642396092534710780807928400933710968692758371685179995431064302935216511975263977106418507962054486681332235744258569388327511319027315732871583044144939186602846286276952528665865910779837872907233299016276300654353544086961790247,
  166683717666685949230934443039382945242387950781509365533856717207639507288885406519965655496432319824949622517935556520093124112889375416535040073392784438565016426383738966059157941710445645367556171165387654630861697175860508874868161909641525267304066801734300736344774587752088030736351253133781154776130886922186678943767949069219892224313186931217643724539909018757265849910498618314547874663916522272499642,
  691080548372094355801539779537291240432589076400968744563156597603345002109042263456953949170724469252457243473055734169375095198712317837982668521314488011390764416944985308374961241954585089034882168536536963578093773733664971651725111851450573433698004345544463285230449134132553370824887108633440695577967901983515612994677385366961481854778001197868927733935348546221778338579196876834265233714390302658681627,
  116721866286522871332064732530747331758876286366053405934009990807681977250223688822928910729024041704834312370972725665190035452073241037621638062281309078695699608729091530135667403988887477308428290232951514814388341934912906411037279988916909284043457092776775557173160171124167388266443592219861257007394564205372051760261825776893739393908018985295128378538469634907820301891297969353666841121983882751655135,
  48636890216651820932616368181583943980583642850750445380009964380466646812921157509662986620182732759902408039313570533829405253807468019702819219438820375577678040384761694686978626994976656823735722034899093287714998415394477148446087595366960578316905434376071798571480445447231672206528225961562623072894411411262590035026939009988410715125470302682063750053900739443334310499773160274550975329370916657697923,
  56793129905084669422453209567271711096986102252599411935334677658648611298319608159294525813011077841248816284425012329451785879921975202841804012982685391181088995957707556556390743942017111351885213833582272115805789150972497906476027719349459142426392876073702522606352467164296952681644198502483656580054741052870729431035070100820234479829134863563150367450260075484042962325213299760008226457243061946698672,
  748631176566226947441953842283466067457939544234685732956943069449072765413052350996641742605475890971789660156205884812926097660770332349650363866843682499111958479291999992764762697484491943376138623790138775641514269075117192235601105747886073980947671259088246562529042230915072596703905781883150027730254864794172375773797132505810960636751873091627922072053749694978752198412921521971757081670338968453483556,
  125854956819090961209051600545651472403019346283672174670504715629980049672662639920370402346849833803297220697953683471992407677552262217146732093280567724739436464613022838356921952720939065858915989802732209094670161658000145144296318858059305233795210912585717452205756635731401526561424430510483962067976367237171473165046096203040117415750682954882708603128965427595543068822008834580966875774247067795684495,
  772844104750544151445849509198597145346059337095337883353255757195313129096073353602167342427016400309503303863165030743176559563895680633269232811474953123234863084017107070409084434679365502979028270335244531715839372225142325093271185082388328612531329245948930228156380267019709171702015348339787525804412069549995497886683718668130458790274003022180268410369928057258828644262252294791404518345423619404301621,
  665186270455583062744178773172838037167133941612936400727931906870705957103224930972342104686422144285538003658209796960945731531598574790602598500888802607605469826262650153960918828010579574532707492292897213076168615204349546127859075121369822515548137232725765757661281401384656808308829522973035567205585573436753581662381633866758979284932396642732994455178086615767435808772511396284442475638453771074499835,
  152162734510507880137305271161093773050038600139214972960678695041856188727325411934533407667870819110370884426349152659856698746406695030774694783694526195149246185288721903679413294029892006462967423693887635819768000082080875107477263910106452823964238548808579312233364362441706652872076757808995760286924170634261404973533680691060653935654075813285261626033901377736977490088140737810106994145633729457719951,
  658012154420947282125681256898249408543308121247805949313915359059532493417460303763811320201055893658528691004761500942134121052843332772236689915521672704065567699495954423429989238085845197041354894215130944919305488102989943994861392534818400768716427144699898893619820328014559896707356918150000037153512196709149518900947457343308612437729699471575957484056179581004164573905064930577775636186961553653944026,
  615428705507757231418899329925323972224847723229424138306586652374928755845478306090881462280251908985094464912559187777960745827418825912141170515398738675011304520607563197301218755879670666723775729317889450362028206594196494031901017051275628265619091676095896079489473636645887129915357412747709466912880201624049697778635387985118487854287857115106905620970003843444040403978643719797160063375906012852008988,
  94932103801589258930946020734043996312492863966159477128499568537442513064825166388250467586683998896153651953745073195367305832168410785372947301681310109937538916201170291296425401856678565592493155878466030966764506085459749289101911267241493726155533335104076769723155629631983234265193767868010643598623554351186788718338822410967828893308518511597982202730594303670175625520613724653084087168540140429866940,
  615050852333315683911421769772221607179053306541497729146931622248978136748134595929469469471674729816029155535438208159800870453287280008771276344768082273744122705039899412490385578817026543702178260644564996784582438618497817627093876914927594586054013398343338919198272284623986807690449070910218265276431430292014786603074602596687629317997355615741223598465822650915044807464334969664382751166524601529215423,
  8777940648413917210200516107508439459402368258359983056998532550247403103868852378382872552732105763280440563247823816678397030271797711110693677114102686911218902515787933260939159391042547326871387708208518544324958929673790260124281196788006818430958229852688474007816142277522509369071935591964299575882475858029712303744074952127752360575949464775001657223478324162097423715526204009210629352618086870140124,
  33551996737901072662635402776300279592092953740154641993322680434584744763682571534257957073371662690536780848000094234676104644027060025668812892626258624992764471264345224210555644826998344531702445043677111385337233546024495692643001083529522177607783169957123371266135508429229049878892507212048347290477942400157168721166699159812989159801708971150917984261093110983147802414158402625428257822224021015391147,
  274039998167391779543254413678645361305795015424650651816713377648206333776553165933507466074237851973535446622481264004948564046595957405983945524928649695161237412771557846841072783363979821073748601802486396883126908857673139680304814060098778908005715418549941253360442528256223367846863048780587428786083421967512747922643064658970133423491088949737870367245068760265235699182701647179810685838430978415486184,
  678377922088634220809874373415517908995155662705464114646940588026494259866519047854145341945616236287056895208019010523711282731916224006113500008937931062442125084825668607629340716255747855408987456547378901159646795577802583579237553971211115979339340327305848967919747247558347026515939485084373695473457453304694816328134419329807190252156322849368761647859514306079310717391497584062489481980397535203965026,
  821888747767423262625220717970537343105554961856216110849898756492378033907728253200219370929565433469893915909114484777985929538563904440410350477332965363052450129557173138512021343193394384244558172797452016347062286183792000088950267405228312251173346361601876432230617651292409221708099295021017212240708445297676158388749189839153641345824394556666735098485810694660993923229283305269646680045629221050548475,
  42657544665749280542721393081058666359769868346162481538609279488226085044189506290486824942721325715920651442675073226610884543333806189011421050939816432285236881505224147533701161269386229394256731057896315637212159364961766832170783924341290489246466297919747232836926594244069947252214722096159792111369841187362389323753320827269291031146188035987002570896919922471479212640682686112718321791437949759277451,
  846277952909125143986946452858200550938240926808437570497193229860009101472091493254703342104746930620737088690621191324613465459372347195665573160092954571630031002253103310806471570718124492751027658843987023231058822087330823447580912422193935785691172550468302252007698516604915672110400427480536028189737607804330843312866282016243734449996292609740984997940773931699373395547599915880897935790583304991102497,
  702645369832276449843731212537990450970024055586719607803920627382848514956282280991222508119866610516303169523805063125963300905897247765924221545046517005222611923582091149721161557190346592483569720181483696485534637285796840736097771795364066092988765350047822147676314568239529321412734772907960235664923894730627911499190584921044978797221903927289025750598284458835685594669072722169296046439287646873476063,
  121396572152588698972735440340550696992676314931653336046214745005703764893212094421920542541364092463186075118408359371210740975146039445682081144436575687152740373092320737732573619826496910280195364242121548584405872459463299651041293369018012436078556039134396640654836258234098583625138599505789869663099716087921770699887235031667031513088098292904428331968]

private def model : ClippedChartReplay 128 542 39 4 where
  core := ⟨⟨(1740731983/1540700000:ℚ),(18513794583/7703500000:ℚ),(877/1250:ℚ),(312503784859/1250000000000:ℚ),(871467309063/5000000000000:ℚ)⟩,![![0,1,2],![0,1,2],![2,1,0]],![![true,true,true],![true,true,true],![true,true,false]],
    (fun j => decodeChartSupport supportGrid310SharedP249D80N128 (by decide) (249/169:ℚ) supportWords[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(360012133933/5000000000000:ℚ),(40132069089/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(360012133933/5000000000000:ℚ),(67086324823/1000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(9476641937981/10000000000000:ℚ),(613479209/4882812500:ℚ),(147649777513/1250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(43215502019/2500000000000:ℚ),(8565469199/500000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(4863209435053/5000000000000:ℚ),(158398315957/1250000000000:ℚ),(67086324823/1000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(2054998497249/2500000000000:ℚ),(1070009072469/2500000000000:ℚ),(67086324823/1000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(71479226191/100000000000:ℚ),(2033783241261/5000000000000:ℚ),(189217237211/625000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(10695443758049/10000000000000:ℚ),(0:ℚ),(0:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(2500030278871/10000000000000:ℚ),(871467309063/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(4372504016977/5000000000000:ℚ),(80750204999/250000000000:ℚ),(67086324823/1000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(360012133933/5000000000000:ℚ),(67086324823/1000000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(179249147477/250000000000:ℚ),(333129023737/625000000000:ℚ),(288349739619/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(168649275927/200000000000:ℚ),(2033783241261/5000000000000:ℚ),(114598360219/2500000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(4865904711959/5000000000000:ℚ),(613479209/4882812500:ℚ),(40132069089/2500000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(9476641937981/10000000000000:ℚ),(613479209/4882812500:ℚ),(147649777513/1250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(4443126843721/5000000000000:ℚ),(380210082747/1250000000000:ℚ),(288349739619/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(71479226191/100000000000:ℚ),(2033783241261/5000000000000:ℚ),(189217237211/625000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(71479226191/100000000000:ℚ),(1606044757417/2500000000000:ℚ),(67086324823/1000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(2054998497249/2500000000000:ℚ),(1070009072469/2500000000000:ℚ),(871467309063/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(8762525933117/10000000000000:ℚ),(801662750269/2500000000000:ℚ),(4286596171/312500000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(8666489486559/10000000000000:ℚ),(380210082747/1250000000000:ℚ),(254056970251/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(4372504016977/5000000000000:ℚ),(80750204999/250000000000:ℚ),(40132069089/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(179249147477/250000000000:ℚ),(333129023737/625000000000:ℚ),(4286596171/312500000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(8501519147459/10000000000000:ℚ),(801662750269/2500000000000:ℚ),(147649777513/1250000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(217870836087/312500000000:ℚ),(1325294409419/2500000000000:ℚ),(254056970251/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(2054998497249/2500000000000:ℚ),(1070009072469/2500000000000:ℚ),(40132069089/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(1030764494937/1250000000000:ℚ),(265869644961/625000000000:ℚ),(27071083839/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(1807880855761/2500000000000:ℚ),(1273363075767/2500000000000:ℚ),(202125636599/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(1851644493951/2500000000000:ℚ),(1273363075767/2500000000000:ℚ),(114598360219/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(3788084488933/5000000000000:ℚ),(2033783241261/5000000000000:ℚ),(542745769461/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(3/4:ℚ),(1:ℚ)⟩,⟨(2880897962139/5000000000000:ℚ),(1149300114953/2500000000000:ℚ),(970992128227/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(7840985966511/10000000000000:ℚ),(380210082747/1250000000000:ℚ),(26672349211/100000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(1575539308923/2500000000000:ℚ),(1273363075767/2500000000000:ℚ),(26672349211/100000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(13762763673/19531250000:ℚ),(1149300114953/2500000000000:ℚ),(542745769461/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(825740924359/1000000000000:ℚ),(2033783241261/5000000000000:ℚ),(202125636599/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(7840985966511/10000000000000:ℚ),(1149300114953/2500000000000:ℚ),(17370548801/156250000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(1799713160299/2500000000000:ℚ),(1325294409419/2500000000000:ℚ),(27071083839/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(7840985966511/10000000000000:ℚ),(380210082747/1250000000000:ℚ),(26672349211/100000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3061018399277/5000000000000:ℚ),(1273363075767/2500000000000:ℚ),(189217237211/625000000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1161249596157/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(67425031229/5000000000000:ℚ),(67425031229/5000000000000:ℚ)⟩,⟨(67425031229/5000000000000:ℚ),(67425031229/5000000000000:ℚ)⟩,⟨(1161249596157/10000000000000:ℚ),(67425031229/5000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1161249596157/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1161249596157/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩,⟨(1161249596157/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩,⟨(1161249596157/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩],![⟨(67425031229/5000000000000:ℚ),(67425031229/5000000000000:ℚ)⟩,⟨(1161249596157/10000000000000:ℚ),(67425031229/5000000000000:ℚ)⟩,⟨(67425031229/5000000000000:ℚ),(67425031229/5000000000000:ℚ)⟩,⟨(1161249596157/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩,⟨(1161249596157/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩,⟨(1161249596157/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(67425031229/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(67425031229/5000000000000:ℚ),(67425031229/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(67425031229/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1161249596157/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(67425031229/5000000000000:ℚ),(67425031229/5000000000000:ℚ)⟩,⟨(1161249596157/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩,⟨(1161249596157/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩,⟨(1161249596157/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩],![⟨(1161249596157/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1161249596157/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩,⟨(1161249596157/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩,⟨(1161249596157/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩],![⟨(1161249596157/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩,⟨(1161249596157/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1161249596157/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩,⟨(1161249596157/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩,⟨(1161249596157/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩,⟨(1161249596157/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1161249596157/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(4091749607343/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1161249596157/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩,⟨(1161249596157/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩,⟨(1161249596157/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩,⟨(4091749607343/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1161249596157/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1161249596157/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(4091749607343/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(4091749607343/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩],![⟨(1161249596157/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1161249596157/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩,⟨(1161249596157/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩,⟨(1161249596157/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩],![⟨(67425031229/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1161249596157/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(67425031229/5000000000000:ℚ),(67425031229/5000000000000:ℚ)⟩,⟨(67425031229/5000000000000:ℚ),(67425031229/5000000000000:ℚ)⟩,⟨(67425031229/5000000000000:ℚ),(67425031229/5000000000000:ℚ)⟩,⟨(1161249596157/10000000000000:ℚ),(67425031229/5000000000000:ℚ)⟩],![⟨(67425031229/5000000000000:ℚ),(67425031229/5000000000000:ℚ)⟩,⟨(1161249596157/10000000000000:ℚ),(67425031229/5000000000000:ℚ)⟩,⟨(67425031229/5000000000000:ℚ),(67425031229/5000000000000:ℚ)⟩,⟨(1161249596157/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩,⟨(1161249596157/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩,⟨(1161249596157/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩],![⟨(1161249596157/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(4091749607343/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1161249596157/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩,⟨(1161249596157/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩,⟨(1161249596157/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩,⟨(4091749607343/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩],![⟨(1161249596157/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩,⟨(1161249596157/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1161249596157/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1161249596157/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1161249596157/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1161249596157/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1161249596157/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(4091749607343/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(1161249596157/10000000000000:ℚ),(67425031229/5000000000000:ℚ)⟩,⟨(4091749607343/10000000000000:ℚ),(67425031229/5000000000000:ℚ)⟩],![⟨(1161249596157/10000000000000:ℚ),(67425031229/5000000000000:ℚ)⟩,⟨(4091749607343/10000000000000:ℚ),(67425031229/5000000000000:ℚ)⟩,⟨(1161249596157/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩,⟨(1161249596157/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩,⟨(1161249596157/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩,⟨(4091749607343/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩],![⟨(1161249596157/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(4091749607343/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(1161249596157/10000000000000:ℚ),(67425031229/5000000000000:ℚ)⟩,⟨(4091749607343/10000000000000:ℚ),(67425031229/5000000000000:ℚ)⟩],![⟨(4091749607343/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(4091749607343/10000000000000:ℚ),(67425031229/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(67425031229/5000000000000:ℚ)⟩],![⟨(1161249596157/10000000000000:ℚ),(67425031229/5000000000000:ℚ)⟩,⟨(4091749607343/10000000000000:ℚ),(67425031229/5000000000000:ℚ)⟩,⟨(1161249596157/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩,⟨(1161249596157/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩,⟨(1161249596157/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩,⟨(4091749607343/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩],![⟨(4091749607343/10000000000000:ℚ),(67425031229/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(67425031229/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(4091749607343/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩],![⟨(1161249596157/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(1161249596157/10000000000000:ℚ),(67425031229/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(67425031229/5000000000000:ℚ)⟩],![⟨(1161249596157/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(1161249596157/10000000000000:ℚ),(67425031229/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(67425031229/5000000000000:ℚ)⟩],![⟨(4091749607343/10000000000000:ℚ),(67425031229/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(67425031229/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(4091749607343/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩],![⟨(4091749607343/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(4091749607343/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩],![⟨(1161249596157/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩,⟨(1161249596157/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩,⟨(4091749607343/10000000000000:ℚ),(4091749607343/10000000000000:ℚ)⟩,⟨(4091749607343/10000000000000:ℚ),(4091749607343/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(4091749607343/10000000000000:ℚ)⟩],![⟨(4091749607343/10000000000000:ℚ),(4091749607343/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(4091749607343/10000000000000:ℚ)⟩,⟨(4091749607343/10000000000000:ℚ),(4091749607343/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1161249596157/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩,⟨(4091749607343/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩,⟨(1161249596157/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩,⟨(4091749607343/10000000000000:ℚ),(4091749607343/10000000000000:ℚ)⟩,⟨(4091749607343/10000000000000:ℚ),(4091749607343/10000000000000:ℚ)⟩,⟨(4091749607343/10000000000000:ℚ),(4091749607343/10000000000000:ℚ)⟩],![⟨(4091749607343/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩,⟨(4091749607343/10000000000000:ℚ),(4091749607343/10000000000000:ℚ)⟩,⟨(4091749607343/10000000000000:ℚ),(4091749607343/10000000000000:ℚ)⟩,⟨(4091749607343/10000000000000:ℚ),(4091749607343/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(4091749607343/10000000000000:ℚ)⟩],![⟨(4091749607343/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩,⟨(4091749607343/10000000000000:ℚ),(4091749607343/10000000000000:ℚ)⟩,⟨(4091749607343/10000000000000:ℚ),(4091749607343/10000000000000:ℚ)⟩,⟨(4091749607343/10000000000000:ℚ),(4091749607343/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(4091749607343/10000000000000:ℚ)⟩],![⟨(1161249596157/10000000000000:ℚ),(67425031229/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(67425031229/5000000000000:ℚ)⟩,⟨(1161249596157/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩,⟨(1161249596157/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩,⟨(1161249596157/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩],![⟨(1161249596157/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩,⟨(1161249596157/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩,⟨(4091749607343/10000000000000:ℚ),(4091749607343/10000000000000:ℚ)⟩,⟨(4091749607343/10000000000000:ℚ),(4091749607343/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(4091749607343/10000000000000:ℚ)⟩],![⟨(4091749607343/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(4091749607343/10000000000000:ℚ),(67425031229/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(67425031229/5000000000000:ℚ)⟩],![⟨(1161249596157/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩,⟨(4091749607343/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩,⟨(1161249596157/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩,⟨(4091749607343/10000000000000:ℚ),(4091749607343/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(4091749607343/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩,⟨(4091749607343/10000000000000:ℚ),(4091749607343/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩]]
  bank := ![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)]

private def tree : ClippedChartTree 542 39 4 :=
  .split 0 false
  (.split 1 true
  (.split 1 false
  (.split 0 true
  (.split 2 true
  (.split 2 false
  (.split 1 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 11 420443714622432192624165540882300092782553661967305987603642356470653566915175583202635345569781743073973854520774096604098864324116978037091150160633463164143525249280 (-7276526300071312016382009/1925875000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1161098202237252223428935865006020826470981674789122717295873059026546286362218649531826229415654793949577488434612913796255556250881210647481608438087450438505898741406207186862132357743057155051683923581307898209175141523849133271202166645276930 (-14491965773786075434658469/3851750000000000000000000:ℚ) true)))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 1911706168173986304416928195710241438111538917289552912159728958038392193376692155398473796498167004502888465142136245350167190965047273692114333541970328522503067373952334065490666004187129663995480584080635757901901463569212849412878241223487617 (-28603063683629480093435859/7703500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 210589336725516975913244127264800145391198707225837925444796045512341613300480866116717972229322391942005091365637112782048040510948139665246065974443495575521208329241852872412591800668299765330223270338151274386187938542241173139074187396755585 (-2072606803127388632101671/550250000000000000000000:ℚ) true))))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 261312115061561310488413020083308780017584994025403430265271903613431460989675896294024849865402385672730516382206519033489701080824611671082476577186815103491180889778014175087347451741948195795305062437607564341763368888727481584678366054269187 (-1818253014314511260821053/481468750000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 577656811147257357604824447433978454120227918378037886126812769555277720363206295507823802332718510186710070882846255968324396225391797939377252611192996265057944885839734621302311029175911679430464964938768524370960687571372852699594915406496004 (-513853567992030379564743/137562500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 11 1117649369234246821656973085143059416307361693571871411707817300108747825559220967850581108999789197772030650924754417637185277444379258416463934499443948379679249481988 (-1453232422815619231087059/385175000000000000000000:ℚ) true)))))
  (.leaf (decodeClippedLeaf 12 1850375608348438334751229662969163125586117096475893674059527747533241542659380106082169745655440624342403746659063516472418935979588971096595853906776749539896478823157852115753844993 (-14539899092504748488947647/3851750000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 774690047765218424134250925302098631332243276004827034950114262494600431013636916675304551657651746515552304895215690672713388763859425026382778973970916767877009755882214103125465035706412593421950041169257334529977424395425380076873944834896002 (-1813276347254316393773823/481468750000000000000000:ℚ) true)))
  (.split 2 false
  (.split 0 true
  (.split 1 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3053923027277223714862549368186233580155987666882428185861240112648702977413974223151200910199094790254064148410913849953837445971433812567528023767474775088662165673235267257843711690151418539394010517406971780948370274738259296601926579325255809 (-44535973201683584708301/12036718750000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2662739532593992866959172221164246180719816446465384910558373793188954367009790271344257060909243755994958245421208374991513826495647532489941158092041363098130491374041177816755365809921171046273062203607500835667053364884449011958052589274743044 (-14555682370329323457991503/3851750000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3180944352386044482161878832917657091069259206590383654139315898723907961873538764504066200439682203023885773100937334288141178869429079214294082748772844779772281577328608712852452168056364244644518595639097020768000670701748894519082326187819137 (-897550222261694291484969/240734375000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2803766709455901706838553931196428410296503757955774365798299728497263277185120931561956769034134093328950749512252787366197009908444827457560690938694489364555970130317514546696603073916928483135135267001410849323799118016914182018727135296704642 (-29110887453491359673564217/7703500000000000000000000:ℚ) true)))
  (.split 2 true
  (.split 0 true
  (.split 1 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2078447578959834997148942359639418089718826624456175212343994838397297346566319966247232773974990810557708865746323152452007921473298682715018159425059560586451110473729776074635844187375269406946535075109062399299036883837020321007428018348589185 (-3189406665301143877407/859765625000000000000:ℚ) true))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 1276449043460376498796748726929062451109680864940558204063863666741943767051986993805634399713684965597718522920149440204203927147034139077247099476895263384955385132411062476018235572820779949752307777949873350246231421044109004343288422591971597 (-257826203987073665777739/68781250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 910108617034202807984955015682491782705544286171589447925569057726741906097877755705328934872836310051226896118519082905380135799266763181852038313330669622028452877565211737693118515781882684677098605087802070839819163679209732928847150332854542 (-7263723507623514425377353/1925875000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 2846753497078687075160228742556133594347779720624365142652704262989835026753227649503430954840102203323824281038862701007714233480287138454627179112704868333097320320133628409914140706190615164894698444016023565781618141205993023208331855584739457 (-1810647021630821559173931/481468750000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 521817477798958744888839221996484447954716017950845125913150649604370642971801687691915743878184843874568282579058172013263799606530983982937271350486599362361503576555582463166245358164213959751754873640733137192579432579359584484089979986092162 (-3606688741336783533299259/962937500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2459377152120385780784102243310612591213098817536196873557048610060649449403128070094428390709950985427248980051381693133254225744906370714192652540772619641541548284627546567266079329407396211599417918058298096309800226312275605036724244419010690 (-7175679868503882322736517/1925875000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 1851906607285047009965119118455605741842120893938764643307947023902333780518274834274052931699438440186731953094166485215406891092102749351616340441364971342300629216358919229733595679788801312477049753391730756086572482098927627151139144011956490 (-1818866192311579818827283/481468750000000000000000:ℚ) true)))))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2280066091330724944453313830240346113687651603759107229952954516211781096446443341629792221079134329951674769571053204951842320710829535446192703719675890014422577225205449049713116554165517575504155285033817910798490956740971744427979526237905025 (-7253984649425106226474587/1925875000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1603598293198093672277949891242928946693809567324429732769377498252281603662478053594580057485675179461709023470373762363918930896561073220350230320989243208733394502071467300189035831679070591777666476066642254992174129552766855664234767051362433 (-14410701618134222918821161/3851750000000000000000000:ℚ) true))))
  (.split 1 false
  (.split 0 true
  (.split 2 false
  (.split 1 true
  (.split 0 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3118699193016121279067744738595507720840360714926889159405524930332293008746719286796317719322087644036043538351891982181028734277536933901994386293608351717597250040228488893186964324563505687006391253231702603992991796546710879274838702711980297 (-1785427300925217488925111/481468750000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2686204040960914806954085460649279015154938574132187082310254552016098821941684562018270589624554196921741052911799967955083640948083675509443329141268912221650073025070372147083927810774199633255503700245273126753699205086561313615766259797410057 (-29110747865870787624386601/7703500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3181980890020249602642354094166378815641604300443756193035445457505820368513839240601347453109677430977250375552299388485468437627867135768826918960031953276629940233717332065683150158346171571678089114369229613596054414720710827965969279356584203 (-513530230828566738461457/137562500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2304094802278235123399674851671769110407409809053365909716962456453042075364679585269061774248977314677748550853841151898192035736719890378726885717172719198332339530022877913921202322728237678045933641372891713094655124506947354853769408325144837 (-4158159748727720895766191/1100500000000000000000000:ℚ) true)))
  (.split 2 true
  (.split 1 true
  (.split 0 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2193994996374072115905991723671622746072487854052466361566197148860117562806762811821491423051789338015585045334051627855516302697191320685789840849705953605485730347868259029861511071390510733516081779116361632657995915752825397836298319815823490 (-27875690207608191998079/7522949218750000000000:ℚ) true))
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 1318935886282284546261017196481781598623318428740892012137374813625648842318478628996107927414976417870150359245774724790870751004750296503997924191801800366091111273053473873353801799746143537287147596479266915136125686784728346713996102960001154 (-3605273963899972304000061/962937500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1052439416764670263275900405827830336875407557639041225044505189334395897056382883762937064039216296061241196969805160787531380301408322862117729883017231942529045114748295865665808911702504591786653020755575363269465304084911719077795909002797321 (-1452367367420659779571893/385175000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 2835478483752109290475036648200871807653034419736877680189099285834278086260572691643581436465088341676144374497031124862449835962096101153222060997223679568721218751304068585766838669548012378298262270972687579143326609778004531586965094266085506 (-1808839783441228326704583/481468750000000000000000:ℚ) true)))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 503175298307440403103309509681564040254830703598259214909387834350231800896020307922680584179215260244871187736493307778539633708896726196947435629023794993155129942194162283310089002550430889513731915742191511947263501535112178912472643223269647 (-14425817789591219213810823/3851750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2386399432816771513150785972189169118041417335397751309373777913410322445264299123298042416686365953243500682590016094450036492851885851270419408331364557238171426328847429283643743910847837545874528159880191627938727649180301205244525271736594562 (-7169209721586632946159681/1925875000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 1964238374739028035449575344994139284491204476053675010011535161106358845764062776044229457706780829053628362706052563058082490256662094745375135343132082330472909051374230243414450291018374891371144900524555993487332014856705128713937089419751554 (-7274888806910461639111659/1925875000000000000000000:ℚ) true))))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 1894280354330909762849911788393754129803135292171161669104502567340299228775200660483902859193581793618653152526253221624003006973633988521782026354921906643945356496632375613400719804148339963438220332071975839397967887457278685037977471302582544 (-1813667266736309752067487/481468750000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1573593322221251852881417475553088501901632401263443750770344736398887377957324559245941360893564867410397467685738849062813253229806898591384158126468485332073444263001726517890226866286417964550230753796978687890389102479147439093302550688514320 (-7221897480343648269696597/1925875000000000000000000:ℚ) true))))
  (.split 1 true
  (.split 0 true
  (.split 2 true
  (.split 1 false
  (.split 2 false
  (.split 0 false
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 173583315251190972156691957269852813704650612698817198274502027546988768511893220381838114085347006415033651123491908027986736009204801478160177061906657991215887409572296564853934315674127993726279798530021953386304903842764340625882148151144713 (-1452509831438259292419099/385175000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 124316352003750652503402288142406038332607914584746370210311559547459802041114615366836341327723992384327917697710139127571551959570178653368109768155453709798767874288747904110472481267238836940470963310671118535397557147992746000087797402394889 (-5814648497620193468018163/1540700000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2966520699704750979653499817271211444153943317544654461696343514581499062684210030599790334079783306878959040294374673411911961873352408278276165577155812552736754027997773959018315817591610893732607464643752494819222861271941859075628664093229323 (-1455335259214779968212149/385175000000000000000000:ℚ) true)))
  (.split 0 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 162176374217181538789225542693561680663574176803583183860258571478496345672481654358006517819195176637592790826103476937918499959888833522084697894826249612337577566165814968146628025844566944534803405482451866347671575407349373655607692049338498 (-1814689124675664416403417/481468750000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1630072784955107261886515847401123702431375256078314635871874445890366171369782353017377089736177167581572664232038805495296867028837012280058117509678343867833729926413528800549629836397098186060809578927169761283763259558911876693405080212566146 (-14548327406100066318343929/3851750000000000000000000:ℚ) true)))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 384170307034304041402595716612832249710113670322704775231798458305404783636172315977243206768294891346203247749840456195419525896222613736858381920786814245195421175450916899539806460628456149848989156567443915798551962995151298216982738841743488 (-2899953774727639110631071/770350000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1168035984738418663300986301122563680438941914041300255464820716763583353004761394970045093567468298300206240296528513669750482519186727483485895519549061314649073693078067319944729327784238172956703833715412619125313115868671338976514911104737409 (-7244349400688572911932397/1925875000000000000000000:ℚ) true)))))
  (.split 2 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2956166341214674744108741090646283053668991095258604173847358286573668864878751775607553983090101997865591698023369081186734370977385350410638826121893957291510457964429343589676896786458919989072062950679937981931243244536187251058012011763417359 (-1819140176175648989924577/481468750000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 11 498238946864581111149899801969558050366855957983295222638373942903438936447040827140001498538107587396626202893284687914019436404586343203445042551426155932681455091979 (-145202286353708190604131/38517500000000000000000:ℚ) true)))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 1623119973374535847060923300428949378998143836182140317854044264362304961059480795566055451970203538283414414697664954410187240400043496203853526812404994209928606044004597573265128620488932836980015248046733528010019918570883407765074421685334297 (-415548569228081746411329/110050000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 1460682010544101136726674312961085116974316222560091241925138646774039745958514228221887035543401374060554377943847977105453584197162068510599458592344910743886901420697102445778062959303592840426830863003245309045425799774434339671551958990405911 (-14506657314266919593926887/3851750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 100128546399380904321975896873997264801729598355481126873871480667179904359027682942941118493503221740917157971710516504321450709443774433829131269292084866380278328008959045871454379767528344709831943347140553685771567864693400731272387121201435 (-14402060098781666841698313/3851750000000000000000000:ℚ) true))))))
  (.leaf (decodeClippedLeaf 11 744977234490100409926164285916842037068671114707547971098002923985746289867184495065980631553986352000546049650334213462005167874352412703817037479491488027614999298309 (-14554412204108948957441727/3851750000000000000000000:ℚ) true)))
  (.split 2 true
  (.split 2 false
  (.split 1 true
  (.split 0 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1136374845676810625981008026888012754884821045300853731814586445475571054858620187566790126199563554012495449342828676381907666317966453797636451776267797636112903208037753502219496604543473181201141454976151280856341893556295358404628777273053314 (-14545538968013279071624893/3851750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1347964201520160169562940910917241442627017532680872174816535433831464977456953964096803591543195318628114168020211124895912881395679380788826419184779700721833634771429367126039179609461976031579242334879334837643929264489251726510381520949907586 (-7268145476368714621864653/1925875000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1872918849156551584285155723888886515990642439989536550926566809229055165784333564494752648359837868343442992627219778161111976563633432903171361858920724771133723240147057216901414153114362994844589611189688260234418437077248382203388679805829251 (-29093184964527421995746919/7703500000000000000000000:ℚ) true)))
  (.split 0 true
  (.split 1 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 652335603445335198322131828675325770098728310341969753475453156740320042227545466585911708996920748099307343504294674159644781052150396153391361550701186869453373037043735398862656897233941049783968297289592416700351800750982941313863295250809119 (-288897247845325937301957/77035000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1822023744322507907125329456822978008849132012517356034916554660873477208577764381593002493583202991342908692694923046184858703505345800275729576456809872903788686288743686052304842199192263424098922404052366658348619186543754249051308896639459616 (-3606449573759052936991167/962937500000000000000000:ℚ) true)))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 1987339007474592683923079464370765057867122787110769146391554852039847990519765428626145966738460896679193909806369529132136666767215435885937583344385542894012221275831143086723859298367531085829724643191779863555931557096484189466881268956872991 (-14410116279672785518671777/3851750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 710066464950335655162594028090603560347205282812713666406710516185328988432219383833963633419006343936167943141707714478480474914042150105335551760864275911371102572099648804737630584814868304520582066578481742877200129859724934332810917655404832 (-28937500150167880575392169/7703500000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 1684195651572498389795289446317166772645454054062122691922477190875188575928321617809225573936668193156243578585808430003515739567023355845180720811528497540385967892775424294222270741531109776308420908573193808995083150168818815910405274918797598 (-1455344329367666346324939/385175000000000000000000:ℚ) true))))
  (.split 1 true
  (.split 0 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1519490746163404501393352369393789923158402731518305196935657165127746354250308831320897012062534660522588715984380013643085534711569541543382660910270510402307838707052559845557557537748856752416558356241806904549633798125661222852696194104770845 (-14459467114428301056421629/3851750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 892025404690065540118580387777206464751121493707826963754299909341624746772265952663350001469073513880797403163132643197157388401296295864159236152366952970273100405611266761275019834823946737604275717183984148508349746388863023087240469918617730 (-14518623249300830710884021/3851750000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2014448705747132739576347553430310151649082142205104587105184381041167587723085709271819973795604190789568345896528703040042006641284316402891264060981086073470572797430872823661181575163804199746649452766976386744675997190794485976758796843303198 (-7243395854741016658328709/1925875000000000000000000:ℚ) true)))
  (.split 0 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2037165745324287554356382620654308526247776500055083233108404170578029536036066905570294365618525215052907085139372648974168247422522904489653369119770326754217035677894105696420506180208439274951645234398721702931224929202998862483440741991006493 (-29052165817124613890754687/7703500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1177334348536549886633042931639805633413073971068721736718948247139075408055822945498488230378648443332509534991233694901261261427515289740574207256683167843008015900869299437553777260651725561328790200920392521873832993217543774980846719670501661 (-14538610245560951737591671/3851750000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1872445289897160133517128296025657746578644018215798235381735406390617979868997886631286700961550888188372512938293157014623399680726199643595237925447959706454145632911228066219803526832914312037520140062504537336389073111408063606292497914478878 (-72664799030645472091569/19258750000000000000000:ℚ) true)))))
  (.split 1 true
  (.split 0 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1732202307998262070922534697772611256009678345609400732551903145083793330725589552291634891522566567064577226259916916527762729407987333109123168732925413193698759594201540419107514239388665357473031086269767053506142590813260808870649900111802496 (-14384703418140788392870257/3851750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 735305837268316015880182232821762059397500571129222357607333082680178721510846860458070221757903034639807681972962194247740478887563414859086698875206119833233018500413681397115161158135743255124904882579488476862040854018482249364403680654737693 (-4047127472103678281439/1074707031250000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1559129487273737687851140333295834561856534890536561040606174417365322335956476009363674186439475006440714718278905033746199307450592690830512971263066325244445995136087014104464810203346475699940181416047361578881797168992307988334468419164319873 (-7248732299089047784113/1925875000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1956852090126456000173146989064910698274561552438215334189751289818069091494322634692060713634450760244165892275906354617434863285834662311888366593989102697511196052212484073203534669967978888271106547965164438069216865079274260080429640106721552 (-7182666590694449357979453/1925875000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1050979147650801401994162049101235742343500609910080507686460112568295486848199366430152698010698259141016918399088587939747394162114541694272585758572815666536233696437465482508360126775443434982526608039398131586066093081421504348399545220677904 (-1810732807239047121033363/481468750000000000000000:ℚ) true))))))
  (.split 0 true
  (.split 2 true
  (.split 2 false
  (.split 0 true
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 1235151373290550728498194130285726231050162920105249320858713172772129394284492168952469927583014366338718393272821937769358729644291903146065177179505766330706523605710161893360396906708045337084363389898600637155216689585309937348693140978348307 (-5814171641994097679538243/1540700000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1014343930291578415869999557409550204250846494226849949061575789658794791012278933362551239808968196866294899645063895995737301454882885990911554834018979113632442776890114696775369036338519007865132202588303182302522735395552708225381260380938532 (-2078220853934573010630897/550250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2589737954301235667522027369557137310242881413205464719618593389816746683400583888129035786361359727894542971038404176448816530227110938664940554350344125873266543178334796462022283102979953382363461047589337195623104157209390670292442871406518554 (-7210227936767570284104009/1925875000000000000000000:ℚ) true)))
  (.split 1 true
  (.split 0 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 753672023474948170161010323120316561625849686919616891633634607861119127994407777293150240436699284309293523214924735633132430599834753619022523987422978669937138970539858138415060766855529970829044596885987155531384723785124332437442451146055956 (-7221245135012412846525783/1925875000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2266955915406947077963608775702259694811008463041501526515046781694934174385718472687380262744524031540148465102742603591392820457493125683697441226031060438987318189492257340135161553384785918669028214141343187297229867700182966165094378958799124 (-14380045864617258727439481/3851750000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2065381344209293138308089796895359054628572685490059848411716641731728126615062608627140028533453426492804170587692722516807892397139461678922120668618660472651710625405173009057720058534289109041537026950340531343621210201685515130919054550774040 (-514364462740560377099691/137562500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 518760141087620817898976483258240415888069032483779447452195006072543784378691494492265413088560087533165780670955734571707754594020525945798867949837407156047889329766518553841815733081304737755819957093829230489734122128605113915943794375065883 (-28935007531803774482268507/7703500000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 2056229155790058029504786215909295380921079308430959738593867600738937170923769812983426015781005303212269144584678433316299315681019484885893174934195408119707472816381429635776706084797485820231051184319839492146991051170752435805370496310444322 (-3634970594838143964543549/962937500000000000000000:ℚ) true))))
  (.split 0 true
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 1796705788412559024677478267563025436149258402447945809471381455857000386859138618445921659966894197105475806978292601788226636816686787742315197368923902715042462788910009869627223827027050488116341171481449805399761927462493265320247339823857941 (-14491156118864015684432067/3851750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1274754247776375609179251276570995403319038410939555370085070061530900275904615683846935534185247969929685021875703443010656496163008001725018251336689049658954410509699795426088009458345753920264396713603197941904278292758023001395434801501274404 (-7262719761976243833353139/1925875000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2031254420294882603085410753639822743125807632340733310306742170897050688517636470618995339221872253380668519731422537185026104435641469736917989779774175089822741143603159521882813762768417690246491846775104711080960714827973308423763077772394627 (-7230011538140125105067709/1925875000000000000000000:ℚ) true)))
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2274369809766780130426236072280801444674330292492454450452136775488334841969012728948745082973906824353438137352711405694787358387438759761297575067197352161261538446978627724011540688279590416265810949095411534893734187702872639632559084919210263 (-7255174008230715722962053/1925875000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1147992949183505388663466310347785787139764487206438799544563130042392904606233664480853354143118205624787521020926657497588300892471127421167270223457205633175844879214705661954631179719380830945542001981827189657984813590605695638791631667872027 (-41566812044791872075537/11005000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1834551875517702174364515295527434816575609321473651034381081883547464738425559777117748465333906943590994439321494762082431696454789981698184399690076668082936502676653518978589297260875713032970452444882344080764099397225567724786937343443833122 (-145239002610201271005807/38517500000000000000000:ℚ) true)))))
  (.split 0 true
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 1989702063230038760383856706508075432862990480256902975475253945903207275236439596264050189906267614097153525668012448948975758013079649456027997117415567672475997459756419643020139592873226903278502923646335111684693531694843690219303545398657154 (-28791535109867725554774687/7703500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 843550190015735264698819874320393455295662648271573903532658404838342122529316376783963294095815335052662990068447555423473455450851669766772294797358799953718072338626109960981772261274345591420736008665965770551380373372166268389436812217577602 (-827332715538110005328901/220100000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1586992593036398884914673911922757246401996941000049947442528305392970605573263975268247133784214484294716120909704979484269148070190853163958764820861981154069071994824846410669240309759885302768870189108306128032199654877893452813755782015447170 (-7225935643827140947432371/1925875000000000000000000:ℚ) true)))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 1978493808188583396584793113965629077675616201629893320931048608603446783978833199300730987472542582957178847493461471716088360425543955834358601802603475066848388638195433371034678393116726632857458645856455089541092533470431886155784369377722647 (-1795782863194811735476353/481468750000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 747142656857795567585641525100357821889416814171688277344708446942653488205868290316308551633713709254437854168181028522460659093802350572310970240730441934414643331936371725974557081076504309980150607182047261322351467298249973335758469444698392 (-14487591688854732532398651/3851750000000000000000000:ℚ) true)))))
  (.split 2 true
  (.split 2 false
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 783981873783573928258144881595501880606661304990789608390545469920268374340189379905800347680934696532619736554263116691503332371344453338304087245113851351096692444622941204076518127775402009154557679882267360637863634940367576779509314727002405 (-937465070158978311952563/248500000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2706643380576750587679111544242866039996327362418605844761455925327577893200707306587703040655164954404878519821724117677616615049491310692537326243619129130150572848495434604471158631896840462344870903759488699936157186211910581971435350722691366 (-1438267415671162376488557/385175000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 181742646740143275563870375832182322144478705445057837796360249018896620487134018795782976198641429760585750894086618865894772997564103446135129360581929156685176782025843758114058246217277180049964275256518059347768721014500390044242963696533798 (-28919018858804796210103827/7703500000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 967128345218709863647146599497478522072383301239986651606748747556984699476154406332372151817478961828926299021328370515255477590698848042274844065971040893785475290405536569509156193186238540619469407415147985592830086764407438564613676491755792 (-3635865515723648361500709/962937500000000000000000:ℚ) true)))
  (.split 0 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 883899230944758236296978258623338082770715587294953217662770805000524065781486994047451770655854751959033570055659848674782726981225111319731047072022683690908503293771956405729649104063497103453867276580363418738548788912824720781616348143636610 (-14545845382730334810672357/3851750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2050518730742374619546124755778521013801921053009948361562308459472646166730938657367923028131429149209737775582515007645319329671953064391764524609599387196057496698592190692210313836912077121604814522319585282447362394566855779189317139002114333 (-14537835897919647806280483/3851750000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1454562310063668314485503682418872768920556940298402128446815029742751433961560729538549592367141269441573622937916700790543261233289408244761809215193880053615782984754439226929897131200528422445920461665734918998615088153571218316099727122841886 (-908020735051436827285419/240734375000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 12 9619968494764674727952392680977362879610672297340180934561619743851261964690663375321771708531092427036318297063614876177850727212944596867069889271600885672963005101214222491037810960 (-14517429961050128838824769/3851750000000000000000000:ℚ) true))))))

private theorem cap_checked : ∀ j,ClippedCapPowers.Valid (model.capPower j) (model.caps j) (497/160:ℚ) := by
  decide +kernel

private def supportIndex {n : ℕ} (start : ℕ) (bound : start+n≤542) (j : Fin n) :
    Fin 542 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le bound⟩

private theorem supportThrough32 : ∀ j : Fin 32,((model.core.support (supportIndex 0 (by decide) j)).witness).Valid supportGrid310SharedP249D80N128 (249/169:ℚ) := by
  have packed : ∀ j : Fin 32,((model.core.support (supportIndex 0 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem supportThrough64 : ∀ j : Fin 32,((model.core.support (supportIndex 32 (by decide) j)).witness).Valid supportGrid310SharedP249D80N128 (249/169:ℚ) := by
  have packed : ∀ j : Fin 32,((model.core.support (supportIndex 32 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem supportThrough96 : ∀ j : Fin 32,((model.core.support (supportIndex 64 (by decide) j)).witness).Valid supportGrid310SharedP249D80N128 (249/169:ℚ) := by
  have packed : ∀ j : Fin 32,((model.core.support (supportIndex 64 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem supportThrough128 : ∀ j : Fin 32,((model.core.support (supportIndex 96 (by decide) j)).witness).Valid supportGrid310SharedP249D80N128 (249/169:ℚ) := by
  have packed : ∀ j : Fin 32,((model.core.support (supportIndex 96 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem supportThrough160 : ∀ j : Fin 32,((model.core.support (supportIndex 128 (by decide) j)).witness).Valid supportGrid310SharedP249D80N128 (249/169:ℚ) := by
  have packed : ∀ j : Fin 32,((model.core.support (supportIndex 128 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem supportThrough192 : ∀ j : Fin 32,((model.core.support (supportIndex 160 (by decide) j)).witness).Valid supportGrid310SharedP249D80N128 (249/169:ℚ) := by
  have packed : ∀ j : Fin 32,((model.core.support (supportIndex 160 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem supportThrough224 : ∀ j : Fin 32,((model.core.support (supportIndex 192 (by decide) j)).witness).Valid supportGrid310SharedP249D80N128 (249/169:ℚ) := by
  have packed : ∀ j : Fin 32,((model.core.support (supportIndex 192 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem supportThrough256 : ∀ j : Fin 32,((model.core.support (supportIndex 224 (by decide) j)).witness).Valid supportGrid310SharedP249D80N128 (249/169:ℚ) := by
  have packed : ∀ j : Fin 32,((model.core.support (supportIndex 224 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem supportThrough288 : ∀ j : Fin 32,((model.core.support (supportIndex 256 (by decide) j)).witness).Valid supportGrid310SharedP249D80N128 (249/169:ℚ) := by
  have packed : ∀ j : Fin 32,((model.core.support (supportIndex 256 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem supportThrough320 : ∀ j : Fin 32,((model.core.support (supportIndex 288 (by decide) j)).witness).Valid supportGrid310SharedP249D80N128 (249/169:ℚ) := by
  have packed : ∀ j : Fin 32,((model.core.support (supportIndex 288 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem supportThrough352 : ∀ j : Fin 32,((model.core.support (supportIndex 320 (by decide) j)).witness).Valid supportGrid310SharedP249D80N128 (249/169:ℚ) := by
  have packed : ∀ j : Fin 32,((model.core.support (supportIndex 320 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem supportThrough384 : ∀ j : Fin 32,((model.core.support (supportIndex 352 (by decide) j)).witness).Valid supportGrid310SharedP249D80N128 (249/169:ℚ) := by
  have packed : ∀ j : Fin 32,((model.core.support (supportIndex 352 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem supportThrough416 : ∀ j : Fin 32,((model.core.support (supportIndex 384 (by decide) j)).witness).Valid supportGrid310SharedP249D80N128 (249/169:ℚ) := by
  have packed : ∀ j : Fin 32,((model.core.support (supportIndex 384 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem supportThrough448 : ∀ j : Fin 32,((model.core.support (supportIndex 416 (by decide) j)).witness).Valid supportGrid310SharedP249D80N128 (249/169:ℚ) := by
  have packed : ∀ j : Fin 32,((model.core.support (supportIndex 416 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem supportThrough480 : ∀ j : Fin 32,((model.core.support (supportIndex 448 (by decide) j)).witness).Valid supportGrid310SharedP249D80N128 (249/169:ℚ) := by
  have packed : ∀ j : Fin 32,((model.core.support (supportIndex 448 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem supportThrough512 : ∀ j : Fin 32,((model.core.support (supportIndex 480 (by decide) j)).witness).Valid supportGrid310SharedP249D80N128 (249/169:ℚ) := by
  have packed : ∀ j : Fin 32,((model.core.support (supportIndex 480 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem supportThrough542 : ∀ j : Fin 30,((model.core.support (supportIndex 512 (by decide) j)).witness).Valid supportGrid310SharedP249D80N128 (249/169:ℚ) := by
  have packed : ∀ j : Fin 30,((model.core.support (supportIndex 512 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem support_checked : ∀ j,((model.core.support j).witness).Valid supportGrid310SharedP249D80N128 (249/169:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases h32 : j.val<32
  · let offset : Fin 32 := ⟨j.val-0,by omega⟩
    have atIndex : supportIndex 0 (by decide) offset=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have valid := supportThrough32 offset
    rwa [atIndex] at valid
  by_cases h64 : j.val<64
  · let offset : Fin 32 := ⟨j.val-32,by omega⟩
    have atIndex : supportIndex 32 (by decide) offset=j := by
      apply Fin.ext
      change 32+(j.val-32)=j.val
      omega
    have valid := supportThrough64 offset
    rwa [atIndex] at valid
  by_cases h96 : j.val<96
  · let offset : Fin 32 := ⟨j.val-64,by omega⟩
    have atIndex : supportIndex 64 (by decide) offset=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have valid := supportThrough96 offset
    rwa [atIndex] at valid
  by_cases h128 : j.val<128
  · let offset : Fin 32 := ⟨j.val-96,by omega⟩
    have atIndex : supportIndex 96 (by decide) offset=j := by
      apply Fin.ext
      change 96+(j.val-96)=j.val
      omega
    have valid := supportThrough128 offset
    rwa [atIndex] at valid
  by_cases h160 : j.val<160
  · let offset : Fin 32 := ⟨j.val-128,by omega⟩
    have atIndex : supportIndex 128 (by decide) offset=j := by
      apply Fin.ext
      change 128+(j.val-128)=j.val
      omega
    have valid := supportThrough160 offset
    rwa [atIndex] at valid
  by_cases h192 : j.val<192
  · let offset : Fin 32 := ⟨j.val-160,by omega⟩
    have atIndex : supportIndex 160 (by decide) offset=j := by
      apply Fin.ext
      change 160+(j.val-160)=j.val
      omega
    have valid := supportThrough192 offset
    rwa [atIndex] at valid
  by_cases h224 : j.val<224
  · let offset : Fin 32 := ⟨j.val-192,by omega⟩
    have atIndex : supportIndex 192 (by decide) offset=j := by
      apply Fin.ext
      change 192+(j.val-192)=j.val
      omega
    have valid := supportThrough224 offset
    rwa [atIndex] at valid
  by_cases h256 : j.val<256
  · let offset : Fin 32 := ⟨j.val-224,by omega⟩
    have atIndex : supportIndex 224 (by decide) offset=j := by
      apply Fin.ext
      change 224+(j.val-224)=j.val
      omega
    have valid := supportThrough256 offset
    rwa [atIndex] at valid
  by_cases h288 : j.val<288
  · let offset : Fin 32 := ⟨j.val-256,by omega⟩
    have atIndex : supportIndex 256 (by decide) offset=j := by
      apply Fin.ext
      change 256+(j.val-256)=j.val
      omega
    have valid := supportThrough288 offset
    rwa [atIndex] at valid
  by_cases h320 : j.val<320
  · let offset : Fin 32 := ⟨j.val-288,by omega⟩
    have atIndex : supportIndex 288 (by decide) offset=j := by
      apply Fin.ext
      change 288+(j.val-288)=j.val
      omega
    have valid := supportThrough320 offset
    rwa [atIndex] at valid
  by_cases h352 : j.val<352
  · let offset : Fin 32 := ⟨j.val-320,by omega⟩
    have atIndex : supportIndex 320 (by decide) offset=j := by
      apply Fin.ext
      change 320+(j.val-320)=j.val
      omega
    have valid := supportThrough352 offset
    rwa [atIndex] at valid
  by_cases h384 : j.val<384
  · let offset : Fin 32 := ⟨j.val-352,by omega⟩
    have atIndex : supportIndex 352 (by decide) offset=j := by
      apply Fin.ext
      change 352+(j.val-352)=j.val
      omega
    have valid := supportThrough384 offset
    rwa [atIndex] at valid
  by_cases h416 : j.val<416
  · let offset : Fin 32 := ⟨j.val-384,by omega⟩
    have atIndex : supportIndex 384 (by decide) offset=j := by
      apply Fin.ext
      change 384+(j.val-384)=j.val
      omega
    have valid := supportThrough416 offset
    rwa [atIndex] at valid
  by_cases h448 : j.val<448
  · let offset : Fin 32 := ⟨j.val-416,by omega⟩
    have atIndex : supportIndex 416 (by decide) offset=j := by
      apply Fin.ext
      change 416+(j.val-416)=j.val
      omega
    have valid := supportThrough448 offset
    rwa [atIndex] at valid
  by_cases h480 : j.val<480
  · let offset : Fin 32 := ⟨j.val-448,by omega⟩
    have atIndex : supportIndex 448 (by decide) offset=j := by
      apply Fin.ext
      change 448+(j.val-448)=j.val
      omega
    have valid := supportThrough480 offset
    rwa [atIndex] at valid
  by_cases h512 : j.val<512
  · let offset : Fin 32 := ⟨j.val-480,by omega⟩
    have atIndex : supportIndex 480 (by decide) offset=j := by
      apply Fin.ext
      change 480+(j.val-480)=j.val
      omega
    have valid := supportThrough512 offset
    rwa [atIndex] at valid
  by_cases h542 : j.val<542
  · let offset : Fin 30 := ⟨j.val-512,by omega⟩
    have atIndex : supportIndex 512 (by decide) offset=j := by
      apply Fin.ext
      change 512+(j.val-512)=j.val
      omega
    have valid := supportThrough542 offset
    rwa [atIndex] at valid
  omega

private def packedTree0 : ClippedChartTree 542 39 4 :=
  .split 1 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 11 420443714622432192624165540882300092782553661967305987603642356470653566915175583202635345569781743073973854520774096604098864324116978037091150160633463164143525249280 (-7276526300071312016382009/1925875000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1161098202237252223428935865006020826470981674789122717295873059026546286362218649531826229415654793949577488434612913796255556250881210647481608438087450438505898741406207186862132357743057155051683923581307898209175141523849133271202166645276930 (-14491965773786075434658469/3851750000000000000000000:ℚ) true)))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 1911706168173986304416928195710241438111538917289552912159728958038392193376692155398473796498167004502888465142136245350167190965047273692114333541970328522503067373952334065490666004187129663995480584080635757901901463569212849412878241223487617 (-28603063683629480093435859/7703500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 210589336725516975913244127264800145391198707225837925444796045512341613300480866116717972229322391942005091365637112782048040510948139665246065974443495575521208329241852872412591800668299765330223270338151274386187938542241173139074187396755585 (-2072606803127388632101671/550250000000000000000000:ℚ) true)))

private theorem packedTree0OK : packedTree0.checkList model (((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 2 false false)=true := by
  decide +kernel

private def packedTree1 : ClippedChartTree 542 39 4 :=
  .split 0 false
  (.leaf (decodeClippedLeaf 16 261312115061561310488413020083308780017584994025403430265271903613431460989675896294024849865402385672730516382206519033489701080824611671082476577186815103491180889778014175087347451741948195795305062437607564341763368888727481584678366054269187 (-1818253014314511260821053/481468750000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 577656811147257357604824447433978454120227918378037886126812769555277720363206295507823802332718510186710070882846255968324396225391797939377252611192996265057944885839734621302311029175911679430464964938768524370960687571372852699594915406496004 (-513853567992030379564743/137562500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 11 1117649369234246821656973085143059416307361693571871411707817300108747825559220967850581108999789197772030650924754417637185277444379258416463934499443948379679249481988 (-1453232422815619231087059/385175000000000000000000:ℚ) true)))

private theorem packedTree1OK : packedTree1.checkList model (((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 2 false true)=true := by
  decide +kernel

private def packedTree2 : ClippedChartTree 542 39 4 :=
  .split 2 false packedTree0 packedTree1

private theorem packedTree2OK : packedTree2.checkList model ((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 1 false false).bisect 0 true false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree0OK,packedTree1OK⟩

private def packedTree3 : ClippedChartTree 542 39 4 :=
  .leaf (decodeClippedLeaf 12 1850375608348438334751229662969163125586117096475893674059527747533241542659380106082169745655440624342403746659063516472418935979588971096595853906776749539896478823157852115753844993 (-14539899092504748488947647/3851750000000000000000000:ℚ) true)

private theorem packedTree3OK : packedTree3.checkList model ((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 1 false false).bisect 0 true false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree4 : ClippedChartTree 542 39 4 :=
  .split 2 true packedTree2 packedTree3

private theorem packedTree4OK : packedTree4.checkList model (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 1 false false).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree2OK,packedTree3OK⟩

private def packedTree5 : ClippedChartTree 542 39 4 :=
  .leaf (decodeClippedLeaf 16 774690047765218424134250925302098631332243276004827034950114262494600431013636916675304551657651746515552304895215690672713388763859425026382778973970916767877009755882214103125465035706412593421950041169257334529977424395425380076873944834896002 (-1813276347254316393773823/481468750000000000000000:ℚ) true)

private theorem packedTree5OK : packedTree5.checkList model (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 1 false false).bisect 0 true true)=true := by
  decide +kernel

private def packedTree6 : ClippedChartTree 542 39 4 :=
  .split 0 true packedTree4 packedTree5

private theorem packedTree6OK : packedTree6.checkList model ((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 1 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree4OK,packedTree5OK⟩

private def packedTree7 : ClippedChartTree 542 39 4 :=
  .split 0 true
  (.split 1 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3053923027277223714862549368186233580155987666882428185861240112648702977413974223151200910199094790254064148410913849953837445971433812567528023767474775088662165673235267257843711690151418539394010517406971780948370274738259296601926579325255809 (-44535973201683584708301/12036718750000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2662739532593992866959172221164246180719816446465384910558373793188954367009790271344257060909243755994958245421208374991513826495647532489941158092041363098130491374041177816755365809921171046273062203607500835667053364884449011958052589274743044 (-14555682370329323457991503/3851750000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3180944352386044482161878832917657091069259206590383654139315898723907961873538764504066200439682203023885773100937334288141178869429079214294082748772844779772281577328608712852452168056364244644518595639097020768000670701748894519082326187819137 (-897550222261694291484969/240734375000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2803766709455901706838553931196428410296503757955774365798299728497263277185120931561956769034134093328950749512252787366197009908444827457560690938694489364555970130317514546696603073916928483135135267001410849323799118016914182018727135296704642 (-29110887453491359673564217/7703500000000000000000000:ℚ) true))

private theorem packedTree7OK : packedTree7.checkList model (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 1 false true).bisect 2 false false)=true := by
  decide +kernel

private def packedTree8 : ClippedChartTree 542 39 4 :=
  .split 1 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2078447578959834997148942359639418089718826624456175212343994838397297346566319966247232773974990810557708865746323152452007921473298682715018159425059560586451110473729776074635844187375269406946535075109062399299036883837020321007428018348589185 (-3189406665301143877407/859765625000000000000:ℚ) true))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 1276449043460376498796748726929062451109680864940558204063863666741943767051986993805634399713684965597718522920149440204203927147034139077247099476895263384955385132411062476018235572820779949752307777949873350246231421044109004343288422591971597 (-257826203987073665777739/68781250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 910108617034202807984955015682491782705544286171589447925569057726741906097877755705328934872836310051226896118519082905380135799266763181852038313330669622028452877565211737693118515781882684677098605087802070839819163679209732928847150332854542 (-7263723507623514425377353/1925875000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 2846753497078687075160228742556133594347779720624365142652704262989835026753227649503430954840102203323824281038862701007714233480287138454627179112704868333097320320133628409914140706190615164894698444016023565781618141205993023208331855584739457 (-1810647021630821559173931/481468750000000000000000:ℚ) true))

private theorem packedTree8OK : packedTree8.checkList model (((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 1 false true).bisect 2 false true).bisect 2 true false).bisect 0 true false)=true := by
  decide +kernel

private def packedTree9 : ClippedChartTree 542 39 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 521817477798958744888839221996484447954716017950845125913150649604370642971801687691915743878184843874568282579058172013263799606530983982937271350486599362361503576555582463166245358164213959751754873640733137192579432579359584484089979986092162 (-3606688741336783533299259/962937500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2459377152120385780784102243310612591213098817536196873557048610060649449403128070094428390709950985427248980051381693133254225744906370714192652540772619641541548284627546567266079329407396211599417918058298096309800226312275605036724244419010690 (-7175679868503882322736517/1925875000000000000000000:ℚ) true))

private theorem packedTree9OK : packedTree9.checkList model (((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 1 false true).bisect 2 false true).bisect 2 true false).bisect 0 true true)=true := by
  decide +kernel

private def packedTree10 : ClippedChartTree 542 39 4 :=
  .split 0 true packedTree8 packedTree9

private theorem packedTree10OK : packedTree10.checkList model ((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 1 false true).bisect 2 false true).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree8OK,packedTree9OK⟩

private def packedTree11 : ClippedChartTree 542 39 4 :=
  .leaf (decodeClippedLeaf 16 1851906607285047009965119118455605741842120893938764643307947023902333780518274834274052931699438440186731953094166485215406891092102749351616340441364971342300629216358919229733595679788801312477049753391730756086572482098927627151139144011956490 (-1818866192311579818827283/481468750000000000000000:ℚ) true)

private theorem packedTree11OK : packedTree11.checkList model ((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 1 false true).bisect 2 false true).bisect 2 true true)=true := by
  decide +kernel

private def packedTree12 : ClippedChartTree 542 39 4 :=
  .split 2 true packedTree10 packedTree11

private theorem packedTree12OK : packedTree12.checkList model (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 1 false true).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree10OK,packedTree11OK⟩

private def packedTree13 : ClippedChartTree 542 39 4 :=
  .split 2 false packedTree7 packedTree12

private theorem packedTree13OK : packedTree13.checkList model ((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree7OK,packedTree12OK⟩

private def packedTree14 : ClippedChartTree 542 39 4 :=
  .split 1 false packedTree6 packedTree13

private theorem packedTree14OK : packedTree14.checkList model (((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree6OK,packedTree13OK⟩

private def packedTree15 : ClippedChartTree 542 39 4 :=
  .split 2 false
  (.leaf (decodeClippedLeaf 16 2280066091330724944453313830240346113687651603759107229952954516211781096446443341629792221079134329951674769571053204951842320710829535446192703719675890014422577225205449049713116554165517575504155285033817910798490956740971744427979526237905025 (-7253984649425106226474587/1925875000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1603598293198093672277949891242928946693809567324429732769377498252281603662478053594580057485675179461709023470373762363918930896561073220350230320989243208733394502071467300189035831679070591777666476066642254992174129552766855664234767051362433 (-14410701618134222918821161/3851750000000000000000000:ℚ) true))

private theorem packedTree15OK : packedTree15.checkList model (((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree16 : ClippedChartTree 542 39 4 :=
  .split 1 true packedTree14 packedTree15

private theorem packedTree16OK : packedTree16.checkList model ((tailRatioRanges (1:ℚ)).bisect 0 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree14OK,packedTree15OK⟩

private def packedTree17 : ClippedChartTree 542 39 4 :=
  .split 1 true
  (.split 0 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3118699193016121279067744738595507720840360714926889159405524930332293008746719286796317719322087644036043538351891982181028734277536933901994386293608351717597250040228488893186964324563505687006391253231702603992991796546710879274838702711980297 (-1785427300925217488925111/481468750000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2686204040960914806954085460649279015154938574132187082310254552016098821941684562018270589624554196921741052911799967955083640948083675509443329141268912221650073025070372147083927810774199633255503700245273126753699205086561313615766259797410057 (-29110747865870787624386601/7703500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3181980890020249602642354094166378815641604300443756193035445457505820368513839240601347453109677430977250375552299388485468437627867135768826918960031953276629940233717332065683150158346171571678089114369229613596054414720710827965969279356584203 (-513530230828566738461457/137562500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2304094802278235123399674851671769110407409809053365909716962456453042075364679585269061774248977314677748550853841151898192035736719890378726885717172719198332339530022877913921202322728237678045933641372891713094655124506947354853769408325144837 (-4158159748727720895766191/1100500000000000000000000:ℚ) true))

private theorem packedTree17OK : packedTree17.checkList model (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false).bisect 0 true false).bisect 2 false false)=true := by
  decide +kernel

private def packedTree18 : ClippedChartTree 542 39 4 :=
  .split 0 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2193994996374072115905991723671622746072487854052466361566197148860117562806762811821491423051789338015585045334051627855516302697191320685789840849705953605485730347868259029861511071390510733516081779116361632657995915752825397836298319815823490 (-27875690207608191998079/7522949218750000000000:ℚ) true))
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 1318935886282284546261017196481781598623318428740892012137374813625648842318478628996107927414976417870150359245774724790870751004750296503997924191801800366091111273053473873353801799746143537287147596479266915136125686784728346713996102960001154 (-3605273963899972304000061/962937500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1052439416764670263275900405827830336875407557639041225044505189334395897056382883762937064039216296061241196969805160787531380301408322862117729883017231942529045114748295865665808911702504591786653020755575363269465304084911719077795909002797321 (-1452367367420659779571893/385175000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 2835478483752109290475036648200871807653034419736877680189099285834278086260572691643581436465088341676144374497031124862449835962096101153222060997223679568721218751304068585766838669548012378298262270972687579143326609778004531586965094266085506 (-1808839783441228326704583/481468750000000000000000:ℚ) true))

private theorem packedTree18OK : packedTree18.checkList model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false).bisect 0 true false).bisect 2 false true).bisect 2 true false).bisect 1 true false)=true := by
  decide +kernel

private def packedTree19 : ClippedChartTree 542 39 4 :=
  .split 0 false
  (.leaf (decodeClippedLeaf 16 503175298307440403103309509681564040254830703598259214909387834350231800896020307922680584179215260244871187736493307778539633708896726196947435629023794993155129942194162283310089002550430889513731915742191511947263501535112178912472643223269647 (-14425817789591219213810823/3851750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2386399432816771513150785972189169118041417335397751309373777913410322445264299123298042416686365953243500682590016094450036492851885851270419408331364557238171426328847429283643743910847837545874528159880191627938727649180301205244525271736594562 (-7169209721586632946159681/1925875000000000000000000:ℚ) true))

private theorem packedTree19OK : packedTree19.checkList model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false).bisect 0 true false).bisect 2 false true).bisect 2 true false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree20 : ClippedChartTree 542 39 4 :=
  .split 1 true packedTree18 packedTree19

private theorem packedTree20OK : packedTree20.checkList model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false).bisect 0 true false).bisect 2 false true).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree18OK,packedTree19OK⟩

private def packedTree21 : ClippedChartTree 542 39 4 :=
  .leaf (decodeClippedLeaf 16 1964238374739028035449575344994139284491204476053675010011535161106358845764062776044229457706780829053628362706052563058082490256662094745375135343132082330472909051374230243414450291018374891371144900524555993487332014856705128713937089419751554 (-7274888806910461639111659/1925875000000000000000000:ℚ) true)

private theorem packedTree21OK : packedTree21.checkList model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false).bisect 0 true false).bisect 2 false true).bisect 2 true true)=true := by
  decide +kernel

private def packedTree22 : ClippedChartTree 542 39 4 :=
  .split 2 true packedTree20 packedTree21

private theorem packedTree22OK : packedTree22.checkList model (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false).bisect 0 true false).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree20OK,packedTree21OK⟩

private def packedTree23 : ClippedChartTree 542 39 4 :=
  .split 2 false packedTree17 packedTree22

private theorem packedTree23OK : packedTree23.checkList model ((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree17OK,packedTree22OK⟩

private def packedTree24 : ClippedChartTree 542 39 4 :=
  .split 2 false
  (.leaf (decodeClippedLeaf 16 1894280354330909762849911788393754129803135292171161669104502567340299228775200660483902859193581793618653152526253221624003006973633988521782026354921906643945356496632375613400719804148339963438220332071975839397967887457278685037977471302582544 (-1813667266736309752067487/481468750000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1573593322221251852881417475553088501901632401263443750770344736398887377957324559245941360893564867410397467685738849062813253229806898591384158126468485332073444263001726517890226866286417964550230753796978687890389102479147439093302550688514320 (-7221897480343648269696597/1925875000000000000000000:ℚ) true))

private theorem packedTree24OK : packedTree24.checkList model ((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false).bisect 0 true true)=true := by
  decide +kernel

private def packedTree25 : ClippedChartTree 542 39 4 :=
  .split 0 true packedTree23 packedTree24

private theorem packedTree25OK : packedTree25.checkList model (((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree23OK,packedTree24OK⟩

private def packedTree26 : ClippedChartTree 542 39 4 :=
  .split 0 false
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 173583315251190972156691957269852813704650612698817198274502027546988768511893220381838114085347006415033651123491908027986736009204801478160177061906657991215887409572296564853934315674127993726279798530021953386304903842764340625882148151144713 (-1452509831438259292419099/385175000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 124316352003750652503402288142406038332607914584746370210311559547459802041114615366836341327723992384327917697710139127571551959570178653368109768155453709798767874288747904110472481267238836940470963310671118535397557147992746000087797402394889 (-5814648497620193468018163/1540700000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2966520699704750979653499817271211444153943317544654461696343514581499062684210030599790334079783306878959040294374673411911961873352408278276165577155812552736754027997773959018315817591610893732607464643752494819222861271941859075628664093229323 (-1455335259214779968212149/385175000000000000000000:ℚ) true))

private theorem packedTree26OK : packedTree26.checkList model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false)=true := by
  decide +kernel

private def packedTree27 : ClippedChartTree 542 39 4 :=
  .split 0 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 162176374217181538789225542693561680663574176803583183860258571478496345672481654358006517819195176637592790826103476937918499959888833522084697894826249612337577566165814968146628025844566944534803405482451866347671575407349373655607692049338498 (-1814689124675664416403417/481468750000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1630072784955107261886515847401123702431375256078314635871874445890366171369782353017377089736177167581572664232038805495296867028837012280058117509678343867833729926413528800549629836397098186060809578927169761283763259558911876693405080212566146 (-14548327406100066318343929/3851750000000000000000000:ℚ) true)))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 384170307034304041402595716612832249710113670322704775231798458305404783636172315977243206768294891346203247749840456195419525896222613736858381920786814245195421175450916899539806460628456149848989156567443915798551962995151298216982738841743488 (-2899953774727639110631071/770350000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1168035984738418663300986301122563680438941914041300255464820716763583353004761394970045093567468298300206240296528513669750482519186727483485895519549061314649073693078067319944729327784238172956703833715412619125313115868671338976514911104737409 (-7244349400688572911932397/1925875000000000000000000:ℚ) true)))

private theorem packedTree27OK : packedTree27.checkList model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 2 false true)=true := by
  decide +kernel

private def packedTree28 : ClippedChartTree 542 39 4 :=
  .split 2 false packedTree26 packedTree27

private theorem packedTree28OK : packedTree28.checkList model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree26OK,packedTree27OK⟩

private def packedTree29 : ClippedChartTree 542 39 4 :=
  .split 0 false
  (.leaf (decodeClippedLeaf 16 2956166341214674744108741090646283053668991095258604173847358286573668864878751775607553983090101997865591698023369081186734370977385350410638826121893957291510457964429343589676896786458919989072062950679937981931243244536187251058012011763417359 (-1819140176175648989924577/481468750000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 11 498238946864581111149899801969558050366855957983295222638373942903438936447040827140001498538107587396626202893284687914019436404586343203445042551426155932681455091979 (-145202286353708190604131/38517500000000000000000:ℚ) true))

private theorem packedTree29OK : packedTree29.checkList model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false true).bisect 2 false false)=true := by
  decide +kernel

private def packedTree30 : ClippedChartTree 542 39 4 :=
  .split 0 true
  (.leaf (decodeClippedLeaf 16 1623119973374535847060923300428949378998143836182140317854044264362304961059480795566055451970203538283414414697664954410187240400043496203853526812404994209928606044004597573265128620488932836980015248046733528010019918570883407765074421685334297 (-415548569228081746411329/110050000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 1460682010544101136726674312961085116974316222560091241925138646774039745958514228221887035543401374060554377943847977105453584197162068510599458592344910743886901420697102445778062959303592840426830863003245309045425799774434339671551958990405911 (-14506657314266919593926887/3851750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 100128546399380904321975896873997264801729598355481126873871480667179904359027682942941118493503221740917157971710516504321450709443774433829131269292084866380278328008959045871454379767528344709831943347140553685771567864693400731272387121201435 (-14402060098781666841698313/3851750000000000000000000:ℚ) true)))

private theorem packedTree30OK : packedTree30.checkList model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false true).bisect 2 false true)=true := by
  decide +kernel

private def packedTree31 : ClippedChartTree 542 39 4 :=
  .split 2 false packedTree29 packedTree30

private theorem packedTree31OK : packedTree31.checkList model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree29OK,packedTree30OK⟩

private def packedTree32 : ClippedChartTree 542 39 4 :=
  .split 1 false packedTree28 packedTree31

private theorem packedTree32OK : packedTree32.checkList model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree28OK,packedTree31OK⟩

private def packedTree33 : ClippedChartTree 542 39 4 :=
  .leaf (decodeClippedLeaf 11 744977234490100409926164285916842037068671114707547971098002923985746289867184495065980631553986352000546049650334213462005167874352412703817037479491488027614999298309 (-14554412204108948957441727/3851750000000000000000000:ℚ) true)

private theorem packedTree33OK : packedTree33.checkList model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree34 : ClippedChartTree 542 39 4 :=
  .split 2 true packedTree32 packedTree33

private theorem packedTree34OK : packedTree34.checkList model (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree32OK,packedTree33OK⟩

private def packedTree35 : ClippedChartTree 542 39 4 :=
  .split 0 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1136374845676810625981008026888012754884821045300853731814586445475571054858620187566790126199563554012495449342828676381907666317966453797636451776267797636112903208037753502219496604543473181201141454976151280856341893556295358404628777273053314 (-14545538968013279071624893/3851750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1347964201520160169562940910917241442627017532680872174816535433831464977456953964096803591543195318628114168020211124895912881395679380788826419184779700721833634771429367126039179609461976031579242334879334837643929264489251726510381520949907586 (-7268145476368714621864653/1925875000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1872918849156551584285155723888886515990642439989536550926566809229055165784333564494752648359837868343442992627219778161111976563633432903171361858920724771133723240147057216901414153114362994844589611189688260234418437077248382203388679805829251 (-29093184964527421995746919/7703500000000000000000000:ℚ) true))

private theorem packedTree35OK : packedTree35.checkList model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true true).bisect 2 true false).bisect 2 false false).bisect 1 true false)=true := by
  decide +kernel

private def packedTree36 : ClippedChartTree 542 39 4 :=
  .split 1 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 652335603445335198322131828675325770098728310341969753475453156740320042227545466585911708996920748099307343504294674159644781052150396153391361550701186869453373037043735398862656897233941049783968297289592416700351800750982941313863295250809119 (-288897247845325937301957/77035000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1822023744322507907125329456822978008849132012517356034916554660873477208577764381593002493583202991342908692694923046184858703505345800275729576456809872903788686288743686052304842199192263424098922404052366658348619186543754249051308896639459616 (-3606449573759052936991167/962937500000000000000000:ℚ) true)))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 1987339007474592683923079464370765057867122787110769146391554852039847990519765428626145966738460896679193909806369529132136666767215435885937583344385542894012221275831143086723859298367531085829724643191779863555931557096484189466881268956872991 (-14410116279672785518671777/3851750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 710066464950335655162594028090603560347205282812713666406710516185328988432219383833963633419006343936167943141707714478480474914042150105335551760864275911371102572099648804737630584814868304520582066578481742877200129859724934332810917655404832 (-28937500150167880575392169/7703500000000000000000000:ℚ) true)))

private theorem packedTree36OK : packedTree36.checkList model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true true).bisect 2 true false).bisect 2 false false).bisect 1 true true).bisect 0 true false)=true := by
  decide +kernel

private def packedTree37 : ClippedChartTree 542 39 4 :=
  .leaf (decodeClippedLeaf 16 1684195651572498389795289446317166772645454054062122691922477190875188575928321617809225573936668193156243578585808430003515739567023355845180720811528497540385967892775424294222270741531109776308420908573193808995083150168818815910405274918797598 (-1455344329367666346324939/385175000000000000000000:ℚ) true)

private theorem packedTree37OK : packedTree37.checkList model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true true).bisect 2 true false).bisect 2 false false).bisect 1 true true).bisect 0 true true)=true := by
  decide +kernel

private def packedTree38 : ClippedChartTree 542 39 4 :=
  .split 0 true packedTree36 packedTree37

private theorem packedTree38OK : packedTree38.checkList model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true true).bisect 2 true false).bisect 2 false false).bisect 1 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree36OK,packedTree37OK⟩

private def packedTree39 : ClippedChartTree 542 39 4 :=
  .split 1 true packedTree35 packedTree38

private theorem packedTree39OK : packedTree39.checkList model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true true).bisect 2 true false).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree35OK,packedTree38OK⟩

private def packedTree40 : ClippedChartTree 542 39 4 :=
  .split 0 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1519490746163404501393352369393789923158402731518305196935657165127746354250308831320897012062534660522588715984380013643085534711569541543382660910270510402307838707052559845557557537748856752416558356241806904549633798125661222852696194104770845 (-14459467114428301056421629/3851750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 892025404690065540118580387777206464751121493707826963754299909341624746772265952663350001469073513880797403163132643197157388401296295864159236152366952970273100405611266761275019834823946737604275717183984148508349746388863023087240469918617730 (-14518623249300830710884021/3851750000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2014448705747132739576347553430310151649082142205104587105184381041167587723085709271819973795604190789568345896528703040042006641284316402891264060981086073470572797430872823661181575163804199746649452766976386744675997190794485976758796843303198 (-7243395854741016658328709/1925875000000000000000000:ℚ) true))

private theorem packedTree40OK : packedTree40.checkList model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true true).bisect 2 true false).bisect 2 false true).bisect 1 true false)=true := by
  decide +kernel

private def packedTree41 : ClippedChartTree 542 39 4 :=
  .split 0 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2037165745324287554356382620654308526247776500055083233108404170578029536036066905570294365618525215052907085139372648974168247422522904489653369119770326754217035677894105696420506180208439274951645234398721702931224929202998862483440741991006493 (-29052165817124613890754687/7703500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1177334348536549886633042931639805633413073971068721736718948247139075408055822945498488230378648443332509534991233694901261261427515289740574207256683167843008015900869299437553777260651725561328790200920392521873832993217543774980846719670501661 (-14538610245560951737591671/3851750000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1872445289897160133517128296025657746578644018215798235381735406390617979868997886631286700961550888188372512938293157014623399680726199643595237925447959706454145632911228066219803526832914312037520140062504537336389073111408063606292497914478878 (-72664799030645472091569/19258750000000000000000:ℚ) true))

private theorem packedTree41OK : packedTree41.checkList model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true true).bisect 2 true false).bisect 2 false true).bisect 1 true true)=true := by
  decide +kernel

private def packedTree42 : ClippedChartTree 542 39 4 :=
  .split 1 true packedTree40 packedTree41

private theorem packedTree42OK : packedTree42.checkList model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true true).bisect 2 true false).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree40OK,packedTree41OK⟩

private def packedTree43 : ClippedChartTree 542 39 4 :=
  .split 2 false packedTree39 packedTree42

private theorem packedTree43OK : packedTree43.checkList model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true true).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree39OK,packedTree42OK⟩

private def packedTree44 : ClippedChartTree 542 39 4 :=
  .split 0 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1732202307998262070922534697772611256009678345609400732551903145083793330725589552291634891522566567064577226259916916527762729407987333109123168732925413193698759594201540419107514239388665357473031086269767053506142590813260808870649900111802496 (-14384703418140788392870257/3851750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 735305837268316015880182232821762059397500571129222357607333082680178721510846860458070221757903034639807681972962194247740478887563414859086698875206119833233018500413681397115161158135743255124904882579488476862040854018482249364403680654737693 (-4047127472103678281439/1074707031250000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1559129487273737687851140333295834561856534890536561040606174417365322335956476009363674186439475006440714718278905033746199307450592690830512971263066325244445995136087014104464810203346475699940181416047361578881797168992307988334468419164319873 (-7248732299089047784113/1925875000000000000000:ℚ) true))

private theorem packedTree44OK : packedTree44.checkList model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true true).bisect 2 true true).bisect 1 true false)=true := by
  decide +kernel

private def packedTree45 : ClippedChartTree 542 39 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 1956852090126456000173146989064910698274561552438215334189751289818069091494322634692060713634450760244165892275906354617434863285834662311888366593989102697511196052212484073203534669967978888271106547965164438069216865079274260080429640106721552 (-7182666590694449357979453/1925875000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1050979147650801401994162049101235742343500609910080507686460112568295486848199366430152698010698259141016918399088587939747394162114541694272585758572815666536233696437465482508360126775443434982526608039398131586066093081421504348399545220677904 (-1810732807239047121033363/481468750000000000000000:ℚ) true))

private theorem packedTree45OK : packedTree45.checkList model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true true).bisect 2 true true).bisect 1 true true)=true := by
  decide +kernel

private def packedTree46 : ClippedChartTree 542 39 4 :=
  .split 1 true packedTree44 packedTree45

private theorem packedTree46OK : packedTree46.checkList model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true true).bisect 2 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree44OK,packedTree45OK⟩

private def packedTree47 : ClippedChartTree 542 39 4 :=
  .split 2 true packedTree43 packedTree46

private theorem packedTree47OK : packedTree47.checkList model (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree43OK,packedTree46OK⟩

private def packedTree48 : ClippedChartTree 542 39 4 :=
  .split 0 true packedTree34 packedTree47

private theorem packedTree48OK : packedTree48.checkList model ((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree34OK,packedTree47OK⟩

private def packedTree49 : ClippedChartTree 542 39 4 :=
  .split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 1235151373290550728498194130285726231050162920105249320858713172772129394284492168952469927583014366338718393272821937769358729644291903146065177179505766330706523605710161893360396906708045337084363389898600637155216689585309937348693140978348307 (-5814171641994097679538243/1540700000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1014343930291578415869999557409550204250846494226849949061575789658794791012278933362551239808968196866294899645063895995737301454882885990911554834018979113632442776890114696775369036338519007865132202588303182302522735395552708225381260380938532 (-2078220853934573010630897/550250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2589737954301235667522027369557137310242881413205464719618593389816746683400583888129035786361359727894542971038404176448816530227110938664940554350344125873266543178334796462022283102979953382363461047589337195623104157209390670292442871406518554 (-7210227936767570284104009/1925875000000000000000000:ℚ) true))

private theorem packedTree49OK : packedTree49.checkList model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true true).bisect 0 true false).bisect 2 true false).bisect 2 false false).bisect 0 true false)=true := by
  decide +kernel

private def packedTree50 : ClippedChartTree 542 39 4 :=
  .split 0 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 753672023474948170161010323120316561625849686919616891633634607861119127994407777293150240436699284309293523214924735633132430599834753619022523987422978669937138970539858138415060766855529970829044596885987155531384723785124332437442451146055956 (-7221245135012412846525783/1925875000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2266955915406947077963608775702259694811008463041501526515046781694934174385718472687380262744524031540148465102742603591392820457493125683697441226031060438987318189492257340135161553384785918669028214141343187297229867700182966165094378958799124 (-14380045864617258727439481/3851750000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2065381344209293138308089796895359054628572685490059848411716641731728126615062608627140028533453426492804170587692722516807892397139461678922120668618660472651710625405173009057720058534289109041537026950340531343621210201685515130919054550774040 (-514364462740560377099691/137562500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 518760141087620817898976483258240415888069032483779447452195006072543784378691494492265413088560087533165780670955734571707754594020525945798867949837407156047889329766518553841815733081304737755819957093829230489734122128605113915943794375065883 (-28935007531803774482268507/7703500000000000000000000:ℚ) true)))

private theorem packedTree50OK : packedTree50.checkList model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true true).bisect 0 true false).bisect 2 true false).bisect 2 false false).bisect 0 true true).bisect 1 true false)=true := by
  decide +kernel

private def packedTree51 : ClippedChartTree 542 39 4 :=
  .leaf (decodeClippedLeaf 16 2056229155790058029504786215909295380921079308430959738593867600738937170923769812983426015781005303212269144584678433316299315681019484885893174934195408119707472816381429635776706084797485820231051184319839492146991051170752435805370496310444322 (-3634970594838143964543549/962937500000000000000000:ℚ) true)

private theorem packedTree51OK : packedTree51.checkList model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true true).bisect 0 true false).bisect 2 true false).bisect 2 false false).bisect 0 true true).bisect 1 true true)=true := by
  decide +kernel

private def packedTree52 : ClippedChartTree 542 39 4 :=
  .split 1 true packedTree50 packedTree51

private theorem packedTree52OK : packedTree52.checkList model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true true).bisect 0 true false).bisect 2 true false).bisect 2 false false).bisect 0 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree50OK,packedTree51OK⟩

private def packedTree53 : ClippedChartTree 542 39 4 :=
  .split 0 true packedTree49 packedTree52

private theorem packedTree53OK : packedTree53.checkList model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true true).bisect 0 true false).bisect 2 true false).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree49OK,packedTree52OK⟩

private def packedTree54 : ClippedChartTree 542 39 4 :=
  .split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 1796705788412559024677478267563025436149258402447945809471381455857000386859138618445921659966894197105475806978292601788226636816686787742315197368923902715042462788910009869627223827027050488116341171481449805399761927462493265320247339823857941 (-14491156118864015684432067/3851750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1274754247776375609179251276570995403319038410939555370085070061530900275904615683846935534185247969929685021875703443010656496163008001725018251336689049658954410509699795426088009458345753920264396713603197941904278292758023001395434801501274404 (-7262719761976243833353139/1925875000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2031254420294882603085410753639822743125807632340733310306742170897050688517636470618995339221872253380668519731422537185026104435641469736917989779774175089822741143603159521882813762768417690246491846775104711080960714827973308423763077772394627 (-7230011538140125105067709/1925875000000000000000000:ℚ) true))

private theorem packedTree54OK : packedTree54.checkList model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true true).bisect 0 true false).bisect 2 true false).bisect 2 false true).bisect 0 true false)=true := by
  decide +kernel

private def packedTree55 : ClippedChartTree 542 39 4 :=
  .split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2274369809766780130426236072280801444674330292492454450452136775488334841969012728948745082973906824353438137352711405694787358387438759761297575067197352161261538446978627724011540688279590416265810949095411534893734187702872639632559084919210263 (-7255174008230715722962053/1925875000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1147992949183505388663466310347785787139764487206438799544563130042392904606233664480853354143118205624787521020926657497588300892471127421167270223457205633175844879214705661954631179719380830945542001981827189657984813590605695638791631667872027 (-41566812044791872075537/11005000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1834551875517702174364515295527434816575609321473651034381081883547464738425559777117748465333906943590994439321494762082431696454789981698184399690076668082936502676653518978589297260875713032970452444882344080764099397225567724786937343443833122 (-145239002610201271005807/38517500000000000000000:ℚ) true))

private theorem packedTree55OK : packedTree55.checkList model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true true).bisect 0 true false).bisect 2 true false).bisect 2 false true).bisect 0 true true)=true := by
  decide +kernel

private def packedTree56 : ClippedChartTree 542 39 4 :=
  .split 0 true packedTree54 packedTree55

private theorem packedTree56OK : packedTree56.checkList model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true true).bisect 0 true false).bisect 2 true false).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree54OK,packedTree55OK⟩

private def packedTree57 : ClippedChartTree 542 39 4 :=
  .split 2 false packedTree53 packedTree56

private theorem packedTree57OK : packedTree57.checkList model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true true).bisect 0 true false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree53OK,packedTree56OK⟩

private def packedTree58 : ClippedChartTree 542 39 4 :=
  .split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 1989702063230038760383856706508075432862990480256902975475253945903207275236439596264050189906267614097153525668012448948975758013079649456027997117415567672475997459756419643020139592873226903278502923646335111684693531694843690219303545398657154 (-28791535109867725554774687/7703500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 843550190015735264698819874320393455295662648271573903532658404838342122529316376783963294095815335052662990068447555423473455450851669766772294797358799953718072338626109960981772261274345591420736008665965770551380373372166268389436812217577602 (-827332715538110005328901/220100000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1586992593036398884914673911922757246401996941000049947442528305392970605573263975268247133784214484294716120909704979484269148070190853163958764820861981154069071994824846410669240309759885302768870189108306128032199654877893452813755782015447170 (-7225935643827140947432371/1925875000000000000000000:ℚ) true))

private theorem packedTree58OK : packedTree58.checkList model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true true).bisect 0 true false).bisect 2 true true).bisect 0 true false)=true := by
  decide +kernel

private def packedTree59 : ClippedChartTree 542 39 4 :=
  .split 0 false
  (.leaf (decodeClippedLeaf 16 1978493808188583396584793113965629077675616201629893320931048608603446783978833199300730987472542582957178847493461471716088360425543955834358601802603475066848388638195433371034678393116726632857458645856455089541092533470431886155784369377722647 (-1795782863194811735476353/481468750000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 747142656857795567585641525100357821889416814171688277344708446942653488205868290316308551633713709254437854168181028522460659093802350572310970240730441934414643331936371725974557081076504309980150607182047261322351467298249973335758469444698392 (-14487591688854732532398651/3851750000000000000000000:ℚ) true))

private theorem packedTree59OK : packedTree59.checkList model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true true).bisect 0 true false).bisect 2 true true).bisect 0 true true)=true := by
  decide +kernel

private def packedTree60 : ClippedChartTree 542 39 4 :=
  .split 0 true packedTree58 packedTree59

private theorem packedTree60OK : packedTree60.checkList model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true true).bisect 0 true false).bisect 2 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree58OK,packedTree59OK⟩

private def packedTree61 : ClippedChartTree 542 39 4 :=
  .split 2 true packedTree57 packedTree60

private theorem packedTree61OK : packedTree61.checkList model (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true true).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree57OK,packedTree60OK⟩

private def packedTree62 : ClippedChartTree 542 39 4 :=
  .split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 783981873783573928258144881595501880606661304990789608390545469920268374340189379905800347680934696532619736554263116691503332371344453338304087245113851351096692444622941204076518127775402009154557679882267360637863634940367576779509314727002405 (-937465070158978311952563/248500000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2706643380576750587679111544242866039996327362418605844761455925327577893200707306587703040655164954404878519821724117677616615049491310692537326243619129130150572848495434604471158631896840462344870903759488699936157186211910581971435350722691366 (-1438267415671162376488557/385175000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 181742646740143275563870375832182322144478705445057837796360249018896620487134018795782976198641429760585750894086618865894772997564103446135129360581929156685176782025843758114058246217277180049964275256518059347768721014500390044242963696533798 (-28919018858804796210103827/7703500000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 967128345218709863647146599497478522072383301239986651606748747556984699476154406332372151817478961828926299021328370515255477590698848042274844065971040893785475290405536569509156193186238540619469407415147985592830086764407438564613676491755792 (-3635865515723648361500709/962937500000000000000000:ℚ) true))

private theorem packedTree62OK : packedTree62.checkList model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true true).bisect 0 true true).bisect 2 true false).bisect 2 false false)=true := by
  decide +kernel

private def packedTree63 : ClippedChartTree 542 39 4 :=
  .split 0 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 883899230944758236296978258623338082770715587294953217662770805000524065781486994047451770655854751959033570055659848674782726981225111319731047072022683690908503293771956405729649104063497103453867276580363418738548788912824720781616348143636610 (-14545845382730334810672357/3851750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2050518730742374619546124755778521013801921053009948361562308459472646166730938657367923028131429149209737775582515007645319329671953064391764524609599387196057496698592190692210313836912077121604814522319585282447362394566855779189317139002114333 (-14537835897919647806280483/3851750000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1454562310063668314485503682418872768920556940298402128446815029742751433961560729538549592367141269441573622937916700790543261233289408244761809215193880053615782984754439226929897131200528422445920461665734918998615088153571218316099727122841886 (-908020735051436827285419/240734375000000000000000:ℚ) true))

private theorem packedTree63OK : packedTree63.checkList model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true true).bisect 0 true true).bisect 2 true false).bisect 2 false true)=true := by
  decide +kernel

private def packedTree64 : ClippedChartTree 542 39 4 :=
  .split 2 false packedTree62 packedTree63

private theorem packedTree64OK : packedTree64.checkList model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true true).bisect 0 true true).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree62OK,packedTree63OK⟩

private def packedTree65 : ClippedChartTree 542 39 4 :=
  .leaf (decodeClippedLeaf 12 9619968494764674727952392680977362879610672297340180934561619743851261964690663375321771708531092427036318297063614876177850727212944596867069889271600885672963005101214222491037810960 (-14517429961050128838824769/3851750000000000000000000:ℚ) true)

private theorem packedTree65OK : packedTree65.checkList model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true true).bisect 0 true true).bisect 2 true true)=true := by
  decide +kernel

private def packedTree66 : ClippedChartTree 542 39 4 :=
  .split 2 true packedTree64 packedTree65

private theorem packedTree66OK : packedTree66.checkList model (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true true).bisect 0 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree64OK,packedTree65OK⟩

private def packedTree67 : ClippedChartTree 542 39 4 :=
  .split 0 true packedTree61 packedTree66

private theorem packedTree67OK : packedTree67.checkList model ((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree61OK,packedTree66OK⟩

private def packedTree68 : ClippedChartTree 542 39 4 :=
  .split 1 true packedTree48 packedTree67

private theorem packedTree68OK : packedTree68.checkList model (((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree48OK,packedTree67OK⟩

private def packedTree69 : ClippedChartTree 542 39 4 :=
  .split 1 false packedTree25 packedTree68

private theorem packedTree69OK : packedTree69.checkList model ((tailRatioRanges (1:ℚ)).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree25OK,packedTree68OK⟩

private def packedTree70 : ClippedChartTree 542 39 4 :=
  .split 0 false packedTree16 packedTree69

private theorem packedTree70OK : packedTree70.checkList model (tailRatioRanges (1:ℚ))=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree16OK,packedTree69OK⟩

private theorem tree_checked : tree.check model (tailRatioRanges (1:ℚ))=true := by
  rw [show tree=packedTree70 from rfl]
  apply ClippedChartTree.check_of_checkList
  exact packedTree70OK

private theorem numeric310Collision37S1Grouped4Support16Fast (p : ℝ) (hL : (497/160 : ℝ)≤p) (hU : p≤(249/80 : ℝ)) (X : Matrix3)
    (chart : ChartFacts model.core.parameters p X model.core.orders model.core.signs)
    (mainPos : ∀ i,0<signedPair X model.core.signs i (model.core.orders i 0))
    (bank : ∀ j,(model.bank j).eval (chartPoint p X)≤(model.bank j).bound)
    (ranges : (tailRatioRanges (1:ℚ)).Contains X model.core.orders model.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(497/160 : ℝ) by norm_num).trans_le hL
  have hCore : ChartReplayFacts model.core p (497/160:ℚ) (249/80:ℚ) (249/169:ℚ) supportGrid310SharedP249D80N128 X := by
    refine ⟨chart,pPositive,by norm_num,by norm_num,(by simpa using hL),(by simpa using hU),by norm_num,by norm_num,
      by norm_num,by decide,supportGridValid310SharedP249D80N128,support_checked,(fun j => Fin.elim0 j),mainPos,?_⟩
    simp only [model,asRow,Row.eval]
    simp
  exact tree.sound ⟨hCore,cap_checked,bank⟩ ranges tree_checked




private theorem physical310Collision37S1Grouped4Support16Fast (p K : ℝ) (hL : (497/160 : ℝ)≤p) (hU : p≤(249/80 : ℝ)) (X : Matrix3)
    (ordered : OrderedChart p (model.core.parameters.k:ℝ) (model.core.parameters.A:ℝ)
      (model.core.parameters.d:ℝ) X model.core.orders model.core.signs) (failure : tripleDeficit p K X<0) (cut : SmallRowCutAt p K) : False := by
  have hA : (model.core.parameters.A:ℝ)≤3*(401523/500000) := by
    change (((18513794583/7703500000:ℚ):ℚ):ℝ)≤3*(401523/500000)
    norm_num
  have hk : (1:ℝ)<model.core.parameters.k := by
    change (1:ℝ)<(((1740731983/1540700000:ℚ):ℚ):ℝ)
    norm_num
  have hd : (0:ℝ)<model.core.parameters.d := by
    change (0:ℝ)<(((877/1250:ℚ):ℚ):ℝ)
    norm_num
  have firstEq : (1:ℝ)+(model.core.parameters.firstTail:ℝ)=(1562503784859/1250000000000 : ℝ) := by
    change (1:ℝ)+(((312503784859/1250000000000:ℚ):ℚ):ℝ)=(1562503784859/1250000000000 : ℝ)
    norm_num
  have secondEq : (1:ℝ)+(model.core.parameters.firstTail:ℝ)+(model.core.parameters.secondTail:ℝ)=(7121482448499/5000000000000 : ℝ) := by
    change (1:ℝ)+(((312503784859/1250000000000:ℚ):ℚ):ℝ)+(((871467309063/5000000000000:ℚ):ℚ):ℝ)=(7121482448499/5000000000000 : ℝ)
    norm_num
  have chart := chartFacts_of_triangle_powers (a := (497/160 : ℝ)) (by norm_num) hL hk hd
    (hA.trans_lt (by norm_num)) (by rw [firstEq]; norm_num) (by rw [secondEq]; norm_num)
    (by rw [firstEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(1562503784859/1250000000000:ℚ)) (y:=(2:ℚ)) (p:=(497/160:ℚ)) ⟨1562503784859, 1250000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    (by rw [secondEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(7121482448499/5000000000000:ℚ)) (y:=(3:ℚ)) (p:=(497/160:ℚ)) ⟨7121482448499, 5000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)) ordered
  obtain ⟨mainPos,small⟩ := ordered_chart_small_row_bank chart hk hd hA failure cut
  apply numeric310Collision37S1Grouped4Support16Fast p hL hU X chart mainPos ?_ (RatioRanges.start_contains chart)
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


open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalConstruction HlawkaSchatten.MiddlePrimal HlawkaSchatten.LinearCertificate

theorem solution :
  (∀ (p K : ℝ) (hL : (497/160 : ℝ)≤p) (hU : p≤(249/80 : ℝ)) (X : Matrix3)
    (ordered : OrderedChart p (((⟨(1740731983/1540700000:ℚ),(18513794583/7703500000:ℚ),(877/1250:ℚ),(312503784859/1250000000000:ℚ),(871467309063/5000000000000:ℚ)⟩ : ChartParameters)).k:ℝ) (((⟨(1740731983/1540700000:ℚ),(18513794583/7703500000:ℚ),(877/1250:ℚ),(312503784859/1250000000000:ℚ),(871467309063/5000000000000:ℚ)⟩ : ChartParameters)).A:ℝ)
      (((⟨(1740731983/1540700000:ℚ),(18513794583/7703500000:ℚ),(877/1250:ℚ),(312503784859/1250000000000:ℚ),(871467309063/5000000000000:ℚ)⟩ : ChartParameters)).d:ℝ) X (![![0,1,2],![0,1,2],![2,1,0]] : Fin 3 → Fin 3 → Fin 3) (![![true,true,true],![true,true,true],![true,true,false]] : Fin 3 → Fin 3 → Bool)) (failure : tripleDeficit p K X<0) (cut : SmallRowCutAt p K),
False) :=
  @HlawkaSchatten.MiddlePrimal.physical310Collision37S1Grouped4Support16Fast

#print axioms solution
