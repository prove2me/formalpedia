-- Prove2me | solution 1 for Hlawka310.collision_cases_Split37S0
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-12-03T17:03:30.108987+00:00
-- url     : https://prove2.me/submissions/1aaa1d57-0cb6-420f-9122-99d28a9b64d5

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

private def gridExponents310SharedP497D160N64 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10231286377382, 10231286377385), (10464268368632, 10464268368635), (10698932430497, 10698932430500),
  (10935265329161, 10935265329164), (11173254128715, 11173254128718), (11412886180213, 11412886180216), (11654149111283, 11654149111286),
  (11897030816255, 11897030816258), (12141519446778, 12141519446781), (12387603402885, 12387603402888), (12635271324489, 12635271324492),
  (12884512083283, 12884512083286), (13135314775010, 13135314775013), (13387668712091, 13387668712094), (13641563416593, 13641563416596),
  (13896988613501, 13896988613504), (14153934224295, 14153934224298), (14412390360807, 14412390360810), (14672347319340, 14672347319343),
  (14933795575039, 14933795575042), (15196725776498, 15196725776501), (15461128740595, 15461128740598), (15726995447531, 15726995447534),
  (15994317036082, 15994317036085), (16263084799034, 16263084799037), (16533290178799, 16533290178802), (16804924763206, 16804924763209),
  (17077980281458, 17077980281461), (17352448600237, 17352448600240), (17628321719963, 17628321719966), (17905591771192, 17905591771195),
  (18184251011148, 18184251011151), (18464291820382, 18464291820385), (18745706699553, 18745706699556), (19028488266325, 19028488266328),
  (19312629252379, 19312629252382), (19598122500521, 19598122500524), (19884960961900, 19884960961903), (20173137693319, 20173137693322),
  (20462645854639, 20462645854642), (20753478706269, 20753478706272), (21045629606745, 21045629606748), (21339092010383, 21339092010386),
  (21633859465018, 21633859465021), (21929925609809, 21929925609812), (22227284173118, 22227284173121), (22525928970464, 22525928970467),
  (22825853902525, 22825853902528), (23127052953225, 23127052953228), (23429520187862, 23429520187865), (23733249751305, 23733249751308),
  (24038235866241, 24038235866244), (24344472831479, 24344472831482), (24651955020306, 24651955020309), (24960676878882, 24960676878885),
  (25270632924700, 25270632924703), (25581817745074, 25581817745077), (25894225995686, 25894225995689), (26207852399160, 26207852399163),
  (26522691743693, 26522691743696), (26838738881711, 26838738881714), (27155988728572, 27155988728575), (27474436261302, 27474436261305),
  (27794076517364, 27794076517367)
]

private def supportGrid310SharedP497D160N64 : PowerGrid 64 := ⟨fun i => gridExponents310SharedP497D160N64[i.val]!⟩

private theorem supportGridValid310SharedP497D160N64 : supportGrid310SharedP497D160N64.Valid (497/337:ℚ) (497/337:ℚ) := by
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

private def supportWords : Array ℕ := #[701856835955444616841499325685347862005135620900342349564748404098899541519083022034255370197727145338518444469848672355567635037181298969125715176530883201238667661693483496227235844266862474809560139160450430592783031381401376026474056566031039137029369433095914913023035556720083134426903383336470157176411367215718755276540622581429101214854546408483634711794599311188326711100326914020458999605930866667743716,
  712460293957434254814625653374694234683466795928851637671791749076720046559800428284828815915930505409607001896079658084448526867120514974376656467551833278818090824812329261187037393110329995273825195548187413105294585821070091586134544470557276684499937058798464539790601929607630367603386710554403981326108516922626485015649999138526787222824310554756113086230029440694110299946587733672757845185853984616333861,
  690309309448263653393640534241909169300319639536292931165776059821742613843569710669780498096281306103232672595153372082375929803758334948624653918480310164566483463349115736509724818382304086403928992639759660716476700342720113642739114351939874815553101430790638968077508254553154960082278740757115262146749625263270032304910265847254771793903939155722522152777679555388879490342930172548500823724777007351700228,
  32917770078029402797077481925598609729164398323171693400044740975544340746486048274520658743243674803653207534170334854447706623911894755256096505267972389263578091049073336626162448658045820277552423048953421979427870954266109091060471121101775395118835538611596813751153920651819348182751098153563918959734978799663313035090497885753157445600562132475948506992021486756438608388827465943490839074906550732860221,
  621414845667858622506294478968022675080805852916903734375878322130556828093478183775299807558499853661010090451591461627164178328781337720695588688644395743567676591343620939763784958508518742185698523467641798394054241019999419876186279298374005415595613994740999212232500312397929741694194303814527667247968901506192318573711089121807501584706105959879865159774418649656377687123257102515203121913270754937022151,
  760913600666440753365770455319592262437935650959460977521541008509277815518683036269143603363974184377933955465625409356206781873209441934002414378615597237459157789154803803665250760173349008594657499147704036507079604966026488549852888067460765990552123190945485879516641627195586000585760615723117947273390781191977605605830493470878398946638222751308371000743734740010082147950461320920518398156688023552767658,
  58723179131266847639365837513530188780373015214036541013745260074857670355549456359779947517838708395123015214928889025574006763712060386338050684927677179579898667790114166414600684056204989688424882215891618881785467124784999460866931123078775743394786859909955615006759686573684338873011198231565464942102138305676954138757708536170360542620114840903859811890291317163903946213777945365510892804765699073073383,
  621744679561251762347117229938527357807789023647316525380335699361940564632893434961386143150976319238078006252740012375478994090072242200946150770729914506614061473581111672580804061724304801915249076273022313897976272014722907804159188005868889169884564381290752570309315915831052162252505941347002537630972950884557477716233896723893648285545564643284873323426737919742126576664102675101814864054651646883769038,
  153035712824251852535760348770466275645368040866263859659778989196647007864481517051617002392313688634521012759741312175437272348589158506554642048376829270510229966617247677350902324024526838911589967649280048699722262950177554487204249865448259003107755238830196516681879955545772056038931782431562259755174712032500726014819474162712143797588137070872469488456598344377755950698633380370371604856469699705352317,
  294041674737230272750587673306747328359207782439696538852349028012989050822357317315159806274974102342335728142176532525946542169262124668621839734645110853856082498036983002737453384749504719365066022933210753706171125815027198273378583525620397897963253236930104365317465668136221742242585533751461302737914626733603828695682263703737335205861971905258761316111427426239190216368556829481072591797708835076543777,
  621053549595783878030310055654804623448185223853458899735657267600080536776636131275937974979210606260509896876495476449775321938612279926237819654058551253919912657183091330013341326617364841766213257192014052485179110674659327666264896920481730471390421346096122506910769139241864679476100178436239634522133150784944286926343195456656392246319765064012475985693479380628267650853137924495342110660458210048203067,
  57642491651664383770111914990035558421799914893951517601717674912532673392413527895601883697635060389463286961793276998713567506007788860226313669801212169782771612212066779386372532651931604345393584974189816291468913344444861808372375642873364873352481373833037649780399625059244852590733128903524209261368137623352061026026855833490401525373797183436172372374872146715538591035443297632963905353365900338347521,
  63746414568063111407149624985545386248927706559609549432137422086116834123902469099368947418637391793240447778917234099253361131340907643559633643745948247831934664418264021684515046966572882883078555672241055740949605340870255746701049940684385629016707454559143517932533184551047664277423178080294143852424752640486857309348238935200382958532045382613684582966714969769552570077752797936467974676434466620521390,
  624743245710574025637604396319697719715835514805808894251925325567378165468194500194438456110040520273159139522230817680169473657687633729851387223483140352065403323519629923896182917304599707228853935324535542878631151180574188046760550355869870744613696643225131646715760201291229992456338349581107743197880699045884471984138938563691925725365376932180223566625920794658102094599667323558922140741133641901316765,
  247081676329561345880702944120726660765080147075157935801683150564109359442508428124969005915234353473168008920242494043993421934227897752495288394485519782069710956487961307711191005288038079454634011286962818952685334325372039026223225931757539887817902663343903839224589729569835372979525290490632304372833833984397411644227390134762515383133703567232784550382102205504841938624267966425965261884662919751233880,
  793965265657786002800360622037054865128304686505958711340781762235240518096440909371379873350402205439127180142865814226575389039577165388661502858750718744548791775215808065992954300285957368526593116341348499391311145008492947633440142653098422446386378093654880983108223985548714149410653108571025938537526873534523055622080065847768616820003786227570327183053393031698930705255165494351863775033478079304031202,
  614496654243679663952957356823324548994307186659774297035277345944173220679747661622364097246072820505506453885134509615823388933351356030681757794313866597604887289964707990980515402173296609377611647304294787890692984440880889015880674949032950552245999482796923450030507042134587618801972583842623669955421083020870217556360932917895334865591060826189587955014609766565568328211739113404676423898230645037204423,
  15662397086125898202219403407265236770427563464376410871864053639786610722060646755613092992945722731085879448892531048142154034835469618975422858092012388928505355853826511928775680457589843873154589211653587638452014787266636964663720717229029025949073432468584288977845673015603939976921131569775077318316139141917014028926219516461192550969710115562533418954393275980550816064243927833047731515153212717504934,
  1414412320142009375735018804759798373427315496278056039806160920517558343477156136633971217546838273803027833873670882441652972810105304517977397893462504734475931235964980126086171454475358302692332825379559080431559665679226000156458956419163091140217759033221547357592518748947075888013884757642191838981961691689237814405414935222205985019437052056921296288974138628790152171665388097358528090338844090851358,
  16905482192911383729897069536148034149751972698973298466802710155903212087615400959999435187880588646426116896341749694055438924573150846363961513180157907754901928850126594578978365631879634954340262652754970325663926720016481970184141071536919972164806550884098696958708794984278654249340899020548145609210380704956957479766097790114523829489713027000384882736016133040004468051116413115818198871046584387055400,
  37923876964459239628123696293380543476450877321262897900990385267593463321543357953155631835118298753833917605131679727817100248932618436893254755561028093798372643383140983099325202526876252601448246202927606755791080118461613454798660531161776462269678926877222197314270484286178759661548234543640448597555325045113646725558628754122842422910744043049275347270644914652210090132725528221983876303008596434611507,
  41162535273111825629327119172464936962420937094108105591621135380970539306869167731516109732504320679734203573805552346613574652335814283791857069352835840698262309262048262217023735647942379294255450976786824704590467219202540298728251436107779057250313846169423045347660984966005650521023029475421251993063074993695949402961358811382610689427419784933427640782405199678202549947380981536761937991557950453821539,
  623346695275243202767300928256017795319207661784868002904406853150072931425929130226749606439493090538224341154052506219679079744202935826951594568949674071312228864840704286751740168702222006015481233656113329199331048984177330255746700348150543238420987392752022382104105644595391637887312556828591477460097727647036841760139301062474245558873400174754489468625624169334873467066386386232375091156642420130276084,
  736218867003575951440003142263413098078482964450652970474495615380197255261506722951795702207798853836220710867375666159318389681105250475444126785207482371387962906080144378289745750219717163574060089528226915349416749466721003952365619469036403305921127837959938832897516996447794627999072578022500208055757298358463602976370414759088635461823325732808885096623537379441693024024825317786301129750308088619106670,
  201929779619028520138913339818393796455542545255162942994304159133495577923893398296028804235399839108988438694181543039519313915941271987448264466441939013504750287376847646984848581862465444192403319360727081880679601960543255019720960164400777799540228789930392939824072154888258478741886539259298754069517787942360134015841397969856961854314874206618174571470424475726516946184860842149758713112424962812381565,
  670029180131703131981320362125068729266133111167639746995748525736472624752591807737860134405617183910672718982850008614649028472966341965984566631770746980509603073090558361603984734546227234343542350181458278475089196064328980114996314903143774355074777337144831721151837208612384370587868784212835176181799060076855930333913724991371227858359751647157652427956422419080647314378671455832193641103899557208321436,
  3802902973579699330915532479118236855047418569912930085909285063766889229105307173659311224774371218239427320014571358708138858216832369346445464443685375738042793155579446176845458026022405651388570098560692682236150441831468700157213760752632794198094512767795142338879358514030095774426396485342860748136461735047067964067191666077546847080607099232229953838701884339328113774177958346271509721210659552308328,
  754840692077169396960833432923953820151257444042311246881889068142646667240996224974056788793025552301525391949144202543579555189009405549377748568875666302271738738305895155645399300977374455549027170141641556640107970840337556685888192979157660470853750652926542215509403473644738783806201459976552114531968752724088838723411350360074298441192113577650981692948840022609212239835709677819196769935633330345181934,
  51021793668374296989641241006115871181353920726679873481776097514036700489200230816542206923674149046033992958234583200949235781179453969256565514450784886561921110729013766520714666915645057395613413312229669942515418226109726410786898841768975837479047191594025982767362477229497508371612970382408907771291153608622472530434566372811897269980222680223555974602325051220248646981112873510363610476230631297008876,
  786616832894447727613644272187310363685265854676833737646312105853509313556696656271236774134067563680920400367568823791087549350259295053308785113296031051556664802985052093431550633350597429516150682563565176152127971261707457462261731764343125624343783171438846607698989982278271134382041473200127355735849177073366279591273771775579201396614382598248597450567424055521300100717650384734625052210445522785805983,
  643054392997875681966189340717107832934732057943530125342673074919869917130862168979155070863497246625958907552261619822372808437717136227474442406956281730442863620336251900501356853043918309155062994341176297774224457289274359212775125010057712746282637261343939698324872935973860255001220428196114592025548890634144027384505569763977699069858140069971834030692753664218137648959444133091087643811235613493542502,
  52932379445410246195158008949883781899449882241040968148354487813949879767658506187349333709071932706154177487141691593356033213437163066589859315399247528438626366681764451895474918878227804140832232606325269660911187453353685973740307639290404941384804504053864681882106657208528867671115087304375523521225613841434885311009278081077079038799008338702657114807241551804938835565525084567236915292371790545570474,
  790121638426219855855378232903880220768030991677667927783761083614930802237493453922579453420413337094724691801939306045610248007339377461471062690047736141816933003316696817885928237744220590111627136751675370084777258408548233109068526703980257537406649481818997032635985225810460248665680718266161539047064668899119376491352585285630165066982778243575761846786484728458863836216934746319080525620010267374599882,
  680648446424400655666124661776880057523605770544839417964706054843187695441037219972344081592442698405525447120131534311567915934969575405991902932552733263160948356368338678740791374614503634664041993595565293577493117201356040399662906254344197740746135164456318813834833726377549899414400961024561126350474781055194469613244519216353937470281336316562283612531320247992376956482633753995104773431548585218878031,
  809564066730752843058169645363165424997166210418812848084136267354779189446246022128412237729433456071977053872919742321391948159326807233502759191994714550083492656973303929003058158974950254086735333865237415847690948836409161384937875353237559626555355467993432727719941421106452091260822816164042578666991986084465314665685673466439613862522275171149163519866967049825191694098671988974932904599032651586480085,
  79056317763565585729748785933343930075231367146411724048190046983836177653288211839635148559465192801489254684932634857154227335654980983596240707909581461244183707296155230764087644118915432572173408627330418228867659429021219880277719139598608394638040144838546780673890003690848126365439122450498577636744431026263842226476530847524584706798754304557246008106140632513826738735605662717054736357179763545572860,
  614308576266800003422911616759853589760185838467069102384419813721726994337496234930518350931469143023210929253845964040622313081135542237282871430886422722571218100880539723662451787129053024201765916289916491180908225826122063091866951800095640046454706174776787544844597986875733735817598453302482912993591305777909128183338872055073333854579628702587181774535199822467332908819681787884996664347407048317312519,
  679520107932020354447255463378364813331411484321110594642829239923541697618395383552905839866360039507533662593250185702091807999225995643377762570278792659093066128070696550169273436826528531045877652341455928881928323018805472566576272667254359543087190066762241702360079078658915486854816918007269801883753670517789988426597295556650736873367049138350155260531827927702838668688154944965523129585235689639327157,
  739329802565379457491707128839586975184800273940814917023613972124314554022362371293838582299517136031104254007240485261983184175780509717920144039761080636476480810658027532878270850198519080821271768333550993825326339781975663244271687999469156677901721426438924109947364471047645771565112345081238787496676059198520984205242120429363231399658435417620303423939883664916340794985935470077604934857106935961112651,
  45503481769335273758492530420612090756930867698155253027855148375392929230231066374531408085418822161547176510096631224163780977254637184054713588934217343970400600764042108960380919973854638004225462018775388818208673926858094191879427590897791601458350914187855769272918354029620641447794978127792704155625434407660936912272268657983609451979585814704597515090242336582370472819990779318279496607886632878053843,
  562775239957701049879906330257137393573635957020001197060456228750234643922454959934209291953456379146503773112828898184890238476286262903062399155265844239093951049246812042875343274075697084023940687489905]

private def model : ClippedChartReplay 64 648 43 4 where
  core := ⟨⟨(112769/100000:ℚ),(1204569/500000:ℚ),(877/1250:ℚ),(2505655196147/10000000000000:ℚ),(1747469418119/10000000000000:ℚ)⟩,![![0,1,2],![0,1,2],![2,1,0]],![![true,true,true],![true,true,true],![true,true,false]],
    (fun j => decodeChartSupport supportGrid310SharedP497D160N64 (by decide) (497/337:ℚ) supportWords[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(43677920893/2500000000000:ℚ),(1731305419/100000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(181130182647/2500000000000:ℚ),(40552199863/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(181130182647/2500000000000:ℚ),(337456049689/5000000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(9725095476493/10000000000000:ℚ),(318582444401/2500000000000:ℚ),(1731305419/100000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(4737102348877/5000000000000:ℚ),(315852008789/2500000000000:ℚ),(148451924913/1250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(43677920893/2500000000000:ℚ),(1731305419/100000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(9725095476493/10000000000000:ℚ),(318582444401/2500000000000:ℚ),(337456049689/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8218865534443/10000000000000:ℚ),(535848707713/1250000000000:ℚ),(337456049689/5000000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(4737102348877/5000000000000:ℚ),(28473661157/125000000000:ℚ),(1731305419/100000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3573154107851/5000000000000:ℚ),(1018341926331/2500000000000:ℚ),(75836217331/250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(1337464551873/1250000000000:ℚ),(0:ℚ),(0:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1252827598073/5000000000000:ℚ),(1747469418119/10000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8743014689303/10000000000000:ℚ),(202405709499/625000000000:ℚ),(337456049689/5000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(181130182647/2500000000000:ℚ),(337456049689/5000000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(4737102348877/5000000000000:ℚ),(315852008789/2500000000000:ℚ),(148451924913/1250000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(7170567224723/10000000000000:ℚ),(166721499107/312500000000:ℚ),(290125850099/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8432287490823/10000000000000:ℚ),(1018341926331/2500000000000:ℚ),(230745071499/5000000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(9730556347717/10000000000000:ℚ),(315852008789/2500000000000:ℚ),(40552199863/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8885005288073/10000000000000:ℚ),(381146319203/1250000000000:ℚ),(290125850099/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(8743014689303/10000000000000:ℚ),(202405709499/625000000000:ℚ),(40552199863/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3573154107851/5000000000000:ℚ),(1018341926331/2500000000000:ℚ),(75836217331/250000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(7170567224723/10000000000000:ℚ),(166721499107/312500000000:ℚ),(17327785521/1250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(15951385087/20000000000:ℚ),(266277021479/625000000000:ℚ),(148451924913/1250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(3573154107851/5000000000000:ℚ),(3215952149593/5000000000000:ℚ),(337456049689/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(8218865534443/10000000000000:ℚ),(535848707713/1250000000000:ℚ),(1747469418119/10000000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(7408090339123/10000000000000:ℚ),(79649450891/156250000000:ℚ),(230745071499/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(4380352287883/5000000000000:ℚ),(32149048367/100000000000:ℚ),(17327785521/1250000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(7199695345519/10000000000000:ℚ),(1326489962657/2500000000000:ℚ),(27373540843/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(8218865534443/10000000000000:ℚ),(535848707713/1250000000000:ℚ),(40552199863/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(8245222852483/10000000000000:ℚ),(266277021479/625000000000:ℚ),(27373540843/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(4249228148491/5000000000000:ℚ),(32149048367/100000000000:ℚ),(148451924913/1250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(4332095290029/5000000000000:ℚ),(381146319203/1250000000000:ℚ),(255470279057/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(1394319721461/2000000000000:ℚ),(1326489962657/2500000000000:ℚ),(255470279057/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(723209234931/1000000000000:ℚ),(79649450891/156250000000:ℚ),(6355360333/78125000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(825628950101/1000000000000:ℚ),(1018341926331/2500000000000:ℚ),(6355360333/78125000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(1893529030137/2500000000000:ℚ),(1018341926331/2500000000000:ℚ),(544458220887/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(3/4:ℚ),(1:ℚ)⟩,⟨(2881404785607/5000000000000:ℚ),(115031263503/250000000000:ℚ),(972266125733/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(3919028768973/5000000000000:ℚ),(381146319203/1250000000000:ℚ),(668536800113/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(1575440452599/2500000000000:ℚ),(79649450891/156250000000:ℚ),(668536800113/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(880779160719/1250000000000:ℚ),(115031263503/250000000000:ℚ),(544458220887/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(3919028768973/5000000000000:ℚ),(115031263503/250000000000:ℚ),(280516803489/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3919028768973/5000000000000:ℚ),(381146319203/1250000000000:ℚ),(668536800113/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3061055532001/5000000000000:ℚ),(79649450891/156250000000:ℚ),(75836217331/250000000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(34005881379/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(34005881379/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(34005881379/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(34005881379/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩]]
  bank := ![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)]

private def tree : ClippedChartTree 648 43 4 :=
  .split 1 false
  (.split 0 true
  (.split 0 false
  (.split 1 true
  (.split 2 true
  (.split 2 false
  (.split 0 true
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 1061118098018377198899970623751319506978684090932574562483651339821433716496584013349184368081480309831179057079710334120461237968039920723055934249208519015867206413565705237745751794720727437524556561458017128646291935801789160461249873537040640 (-186996150236156632893/50000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1160942389493746434310220117089211069640547639835367840822845741281172153281525081252970811896563078056008523258230752726941514119588993760262154119615154042158544562554162472159482607552315278262805077548969367377166638062962165723963813883154562 (-938424640688790835641/250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 847111795318559899324437191827106175387816052290103336781456694776261230037489384106598132341915911517396033992978259970047059004666430324332603960573533381793837284292114821250670364375752967923378735231850462089827960365185234234115622518862081 (-469257546727429035861/125000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2012791287409660062104374557086518981700719242496482557971504559692718334619025016509498686580950134997055113341567570859458007969747163584921066097329682718538944565516675548320603492577779720905621072361006146536495468491222377174758737389191428 (-925438612710675853143/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 213442752011093954115373849973606775548278956255266018867804739904407851237507190536262172088353216797395255708144288735125496093461281805328682061463976007368037212192809937146841390384541147960955412075149455749890670408445178927695175773749508 (-938141331124452999/250000000000000000:ℚ) true))))
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 361037714713937744003723878372834902823477245826490808366805152391205284978647409220963072739066210659329445261760951477146141166744394789361541626618444361647420095238955638122748464243936563609620865810919132509613053532340213980519360144244997 (-374714448261944042361/100000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 792779693701406063214593307092977384812075065334068353761177213236440273437081406166047873442535472724464412697888929601939365014387923152384662903607271661612236696043800787293851627732891110830601272908881838521195425539319523551772711514616072 (-1881571241552216690337/500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 799438409379783465234141701285297449060007041210299170485819324565530779504843744853425119608243110134887471146267948392001883850419331387320970454405278679493365078080096458208879857617758588246613635161286756285077717822781169372819902510825730 (-18829631800179140229/5000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 12 6802961673251677419205427102023748699014892980299089240360432121859354762533196024119231949358813433629299480690681978237921161477220528608015643481525172674469339913751594838385393922 (-14699492601443019993/3906250000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 909228543316788208608670647681257914192713292069761523588024047787664231871625554419983493466738142386542397267133225502684142016428685605905755806270126188384773777633195813753556310630314181236224752169239369215604064937415087474776760461164802 (-1878998474380656512883/500000000000000000000:ℚ) true)))
  (.split 2 false
  (.split 1 true
  (.split 0 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3153943790755980848407045845364099803854594032924459133037308274946709077135759530817763085961970890420842394953701166524165474220622807860957606029885928737553775524040287624241829502560673127222309900940341643872271291844679963474015981529280640 (-1857794580740791173/500000000000000000:ℚ) true))
  (.split 2 true
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 2885051993334942787651094710116276284996698653362590180816415435850288538320162139677822740431730275136433118015899778213487439102968368589590970908509748537480663704762068344248470600398835397902873841763463448309068988358496766299512363633578114 (-1882251304702888767/500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2108611931109781086831360964213844560103798847246116071703384956460577532291623512205268434404444356735303844345679047574331269983003653354961660280192492505039987795350872711096029900878894965744666137670716819873244033770745353045621715954266380 (-1875858394256673732567/500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2048111030546545946121489221345216671194200811908156066768441729189288093895422627619995123521256634448218885731309402389999956341875046575757815375740103712252854161950260690080918684623831089980315677314797886776077685065255630631914439668494466 (-116603122672376217093/31250000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3238757808710446637531765773618159578416673088870208155506753185704673329585624165124760787338754254735498873281840228849239757992230281667481078052389529555393934950720555399794888413618149743194269732349897783690194163313051006447628295694352655 (-1871556981748652193/500000000000000000:ℚ) true)))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 1103640963746382212560727330388238165036192490979790988070214565825731194122462153845819909969691812998683955253379143364205114919459864976251795971907188519394153192595866250738439290957975588035192092781033952897489600341304279940917916021121292 (-74756845859147827797/20000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3195325462279501854783631600038784420560833053127621919523245254906097802556072557523660248746526380380348953564675753737293329025389376346603688858014850155321851127940248084790912359867463682172662068475266869896918910561711694768708463782613263 (-1840135507448310079707/500000000000000000000:ℚ) true))))
  (.split 2 true
  (.split 1 true
  (.split 0 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2171730704558137328884600709712237171708711234219874094388767005895637853728944811237945937269005432807685089768248437460566433669490054149145906304367276369023529510661054727962599164274155868888201033277341569731105039250103680807689331248980096 (-1849889592731982152013/500000000000000000000:ℚ) true))
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 1245626120697458325376843347353896272082945916774988952048545004149868934619260473678988465881809431682760985915608354982739276325130423540034058633204400647126797807472800192991752298118969977985041898125070604965968312646849330430786605682065538 (-74741232360911361819/20000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1062521584821841659691498121857825472568802660673674800041506096982404659759981310016612938932471963360133344929710930471399978138353796082785562748673707344156999553506178752800947548727022772485341609090740388533240469946448678922484724635488530 (-375793197709102722657/100000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 2719502620363627747022226007835956017354961022112790649752832605176416994397070080307200352244697742768693176776066878618959745987459009970784525755637997437560715739245538630665492110504962514303205599219517933533020958939301769610617326442168450 (-187179014656724080653/50000000000000000000:ℚ) true)))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 536635993811053810065154589030856935501262540927895317437682934425291255020131448935051673647268381125533151871522770296631282313986766987464960470301164920727722825368306833849067707496817538904035262624380598290545947024846852512848080626327820 (-37323998507850818127/10000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2578276262617468816236067473468835848773185002039152444173182280495839839310505558683467139905433445639950763319272059345674868983635537030076262749152364302912667234349295238898704280138346791698064757053606923413885928469646806942106982362579074 (-371875575045226160577/100000000000000000000:ℚ) true))))
  (.split 1 true
  (.split 0 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 1420864092592815573682578823948986839869917732097014115647622487130674939161535783081975576794325161038511035447653120158921417109969689887367371434157026568485410519922340261121615025227133265384367543860131118251088793290462631782990889302564994 (-935983109459506997259/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2616374275642903783182215975604284139188940570116041741228765226057158001638885956421001537098373850869106312159569625889434022881096935699274474740388237508087751017663675517998573997976064792468462179488005865598597056186660486508080677981880450 (-232480380185726517/62500000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1913828289814181765737871727202756357229135913580195915985315174423924607732041858936875132052943543598872009766608389908273102339717576113643175511343514764744307861426339517859838378631935394502222294434793764347722204751865156630450993415032962 (-2894078050756609251/781250000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1245472808459364750764576820157147364237220383499331718762752720702245395331794793331278270440378028346535091833065275144561426618107033243970847761759745974794705749963851427838517635334253210879304570025031820968812406391774239158273525136711810 (-468853689047773923207/125000000000000000000:ℚ) true))))))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2385897690777628561109579519790728167655269642405503602334149475810129595847706042838251657781237988877303131148386907995776911066305861882782393729199242111929233835713188220036432604104188777987872113954831954855258602746816095674952528229728521 (-1876731424389793637973/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1737261976512386498744415578636790770540341522953589819626161748860756286328983677336367489970501963376224704132442239892478619056523895959571089782840985484158134446087034079672308624793459829011126538916620225651655380652539561192776994977120521 (-233179152269642495109/62500000000000000000:ℚ) true))))
  (.split 0 false
  (.split 1 true
  (.split 2 false
  (.split 0 true
  (.split 1 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3005059374715246451877491024351303485385829382352482814675943747101693671152857857710544154065568273468877715717740926158098894929195645289745665846894221244971672409005914847156908609548831526924659163757503248219547735564755080338157914029428865 (-1858592192513882901/500000000000000000:ℚ) true))
  (.split 2 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2891691173814786778723077416528512854533023929458520646936971712056901840425207184164295441421310429532921464624873470028215099003433862315568329534918703040962622416757298067793776056835013729809624422211825305714418351256068152009368621428097154 (-1880695035815236239/500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1525795093340378472970120033971444129591632370144557519040462736227241085301934164686438817786246832956083014268933493436562070332909416617503021718508935307509677117418234542710798069150475030683669043385724659020292588971057329590065126969344270 (-1878194279527739509311/500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2121506855192646777449500713098823715884017889034519662773400320619050321451282453465695298358528112536881917679201146066498519515731257725704636218197961130304323410919627671711801086592752252663077312307749778305068679751540467988621919879332102 (-116454857833936894617/31250000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3255328579937163472925587112089130347302698345610055185192918443185705127570565427176269192785582489212049073638001642145280361889075977322790973223890514310961597727586448503258951999084985795918499637838112993764309290410786431615649354743414913 (-9373451695057477821/2500000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 912906448168217012880389763243934980999564749813666163842210802449010543021347187987157930435704978579383347935898687610902230936053629897654923994079715944565529957652683036749291266858576511566441525834832753560752674560213495306615251666473090 (-233430774651221714133/62500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3191440301995094201329071026408794188453179375546663170227531665135266050315732167687172675221222379257193183094606010035357603448971624380706372863246025022500977924620600049913335644356811656793157436655556257671935738018182540595600238364176513 (-588127397788670397/160000000000000000:ℚ) true))))
  (.split 2 true
  (.split 0 true
  (.split 1 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2400301852205354660563073257070958004213215675574151248263421667112827311177503115952774584237409261525720175231235369472425372132305463156429614080914690262978910219035040982159729959393385857747786875289532840360828478545240095384802717860974721 (-462591932781737048109/125000000000000000000:ℚ) true))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 1388119244904276214990196660988538471937728561771118970479050852478206595277581243016763162018169114771298560165131864304814127735493356496293106418495274256367219403633665009521096105608473519693825208206729589018093957916540496181051611690442883 (-1866607467957794927169/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 958625272376355779058036285231711508011809535569060266803902990718620937026635037830798416212483675438354407462579066528243193347757276528066865011693928484709142388076723727870282023698907954248213020928050690291454712369325861021346091044339982 (-940163656163714993121/250000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 2574387039011765505382823884691583199738776345500489599968886396176366500012853625105907309018600245074100062847136346028231134201342539098751817284709868268345118623216503375689496353003976609517930818426948835669459149924200137254421292911734913 (-374263802709031824579/100000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 506949316335656870087782706843552136167139492994539570857233119035861121318433983641975519792636659258000043397661838117683158796849581838167688423392734843340181241277796476938096684410793552446680964794301093492671062912151498184722529781784706 (-934052617649616458451/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2480221521519156473977780302087960153424415309266510829524639085833281776671380804247679290371120428527823750746450481969995241060055314157620225402601568620258030952268166972828929953234285920558484472168741665645784181574453560911558321579769986 (-929033889098491240731/250000000000000000000:ℚ) true))))
  (.split 0 true
  (.split 1 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1445673664496119893249543346791046410960456693108809688690268435747781537599778044017109400586299619876308975165591820534943490776205355707109091196746279090673729340173915964222610365873672605949784060904869630373642567694360157249674892892078338 (-468067248531443752737/125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2715395488130013218930162892169595927120360888567651662443057700125164514718191825593935287516603091770272504131967969976556939449517062143155059879958497491573340694290743713542697529159193476624432396266570660345625469287066079516370204371792001 (-929632413677955407367/250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1855523510223188190679640463069340151493579126882427223737427510254415747158304086950659529979206646841601348837073751031837105982034439083334759437372785251215862210500123004324669199467632271806201382404916513198381575943237722890763847455375618 (-925617411940914597417/250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1317211761753551595391509449728243098643601574333259119061569326908753485810581493936099469208351100471584048137795485194155390563886706529807179052784712758515102960223787985970680990490969730070074676611411541176193809352647528389370595190411394 (-1876701266456154045477/500000000000000000000:ℚ) true)))))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 1955410418521591212906684547984035260554339901784261531577564377069364500356172836610647032981696635062886583425181060637337352694590062270011302015905451116880921475764635271025246247733116317489018212480203655648471654834139020920820154869694593 (-1878575672425765206123/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1506389374102432857115053613283961652523169687120272448323957410416250481211542077935118918728102005739571741190413993434754769591302415127595297523164659098625633316522057439605970556152515930121809832602730002464504839536753964059128788764492045 (-933609227924058680259/250000000000000000000:ℚ) true))))
  (.split 1 true
  (.split 0 true
  (.split 2 true
  (.split 1 true
  (.split 0 false
  (.split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 176074287486636935821385120575102808114011764208447880176568877472122600415771954645557641781811662565978629147904396241424218278839564206034735702774911811683871727315952671343321133212865838866484882178639899044556461678663779947638382605799692 (-75265851649665177927/20000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2335800377404774472505212707862498087978963316014397769400005665988888529916604889521786100908259356924048418460146223606554605474863918071017810812924156856770387812889965377074906070804919339933024331913609384800790659446407368046129850212491532 (-939738100563727346637/250000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 289725774812768731506742295226946630073027677581146794414649878439124863914450752190513579823671645627387025245142030312100720908773927534249635578649221649844651125661416415784866718472253779779314197975784316833282519395654626622081398495494272 (-234542200522118428389/62500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1400823166839344098147308555590605809030004117677628548067769069074291386362601219490507577771755722946113564041951132471878829228994152748614958356668056669176930762624306079368818474922753561307031294115679147993551676546157186912215485576220940 (-1879787636429927860059/500000000000000000000:ℚ) true))))
  (.split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2899066935467081166968681036460999976283146010002473494789757010519751673336246965992476985573858394133772469396128523326042917805184410093107248133236779990065145236313899654809215207444540540243124186968941527512537358822491649476332036053434639 (-935872570207847325153/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 648529052799827355860668322485495761407196010588678448651855413814602761100610160586040864883698785112764403631329570430224976571992428741571400986976177644619906052216216796215610676602978078605620222687347359422123307617687455302851648574439695 (-1875444143418913446897/500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1675730737484614411830670674649225326588579685332240867089956932670687024208730590345447124307908010762014757185062373717322693235559579844006217214696514649355345970084701732471720713682888077884184338063564570329656296586906581673919598861123855 (-235343698440268173867/62500000000000000000:ℚ) true))))
  (.split 2 false
  (.split 0 true
  (.split 1 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 452849371017877918289295931667886800182146481107339332059665263075999937481969185167877652268262214105346355347112613158993382328604092820481105573515861294726793873930905786834401101438145074738459492343954797233319432576742876513916019607310618 (-29200461695883809103/7812500000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1477075089604953639967199356667215114338859275931807626537637596308699820626881246296609859720223315639586570856740696258489123203288724080365647825183620502065489490846473713195945562751731707716145416375407968577755054845631426407395605916582165 (-1868423693983199197929/500000000000000000000:ℚ) true)))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 1914024162738147543018028161295968508175187546655766440552199071031874950795935248908616052421141419718856051651035520679927604693902912617098454711907759820762319460569172414909944485929412328947915591916813517521805750150463631782522747789148442 (-1861929516034169101137/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 684688184347315149735695444911784368134482739547409794871744323889747976006797978422438816058930950062058258192833935453129412802082566173938297047138582927595219649029955145494194490706708634045838618402632240721423763805654303729509353050615937 (-936232096528389888627/250000000000000000000:ℚ) true))))
  (.split 1 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 12 5994793880293114058296114750318072728695212652282277040247331715779291148697670966624945713454732134004907653593585940025444365078160669473096835605185675851944614203217326458322190622 (-934970252653072885797/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2892204871395431741558975371835567188413306958195948346569719460341111289978187139395193276772463077319426113660928810313339970829343306734407488435208519573657226857283858219505282099477958288916149934164998389043634604778980045793500360695775520 (-466078687522378119/125000000000000000:ℚ) true)))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2884015507794600321256911729845925919935914861723727005719443449151974820523485627490467596552157503301868986953516502876377578417193587065589238248226080170197665136367813052049732083884915343634113680431330710480792645763669558715652346013520158 (-466002636620709876057/125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 12 516605212046850616045518522323917482784651668309161824994602961446058419883553406619646489918473837271214235659293473648748378913615162645303868183416667440469894690679219717332975746 (-1860069796929457158957/500000000000000000000:ℚ) true)))))
  (.split 0 true
  (.split 1 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 938083490179408677447086129842186225524751676834769165815707152373048267714675318761092848044890782857431598221783220409598557417850496490908698101501405181625911769449379882493051771555204660142552337293392607997697583635010462936364629688848666 (-465557196605011886577/125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1264850943996980096284509592139343160274487821278942594260596393368640488493111150297931124732236077450152069285329893851694847572800985755479464198609087157454743691855487946479970764188193036345567910747521577925576754989833163867498833365962882 (-374263754203292224989/100000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1310948855244400669490868239796335706297612224371449397354659974992380969949154154501372188290193667489774383233999940279960442905851904329089839277878240204690366342811201078464617447790535474245320608385940072693982018263291892116813180098793756 (-938576093040679583469/250000000000000000000:ℚ) true)))
  (.split 1 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 11 1371430777781856622475238267422106497290502781808117187358700423402562065670534742282491771588119921842051645239961274968177939859649132573578942959270142665209409339678 (-372648796182741541143/100000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1515059980807412612880921881598480163994588546905838494124462152316573340480528944193030314877946373420498958726610293934641926670853389423163927730669163983606948115678926025341606491271539682009834561898926975821381946264579664285903532136558722 (-1860913108488828262377/500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1388354891492457076790560064485117066163492145688706018178556080680868649395680328814784102965708938378978457370665583533240793913928368662426307309808542929942510297878898297501123368684050239554575944267638703022835679060104259406842593554628898 (-7522619584580481657/2000000000000000000:ℚ) true))))))
  (.split 1 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 12 3009191596121291444925441332455630577424277922788203430290222837999687029396066693630633093965302890469348659135710890462383242379766329356031007402300547615643685596408020250973053058 (-470437882710471279813/125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 954097195684734253611487440975655972323973635177565023091512192407394843483070702652833529211318193552899405203709155035943265359573751858199075777962639970520085185443134065741907701745468106966822945436374073084244263267726548662680890944495747 (-470033379616604144637/125000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 624312908134117701217029865637502335320892574797794007973329334039858772681905916458123592829222003578159231006611870838000993256482951896969146365166464430024558959186907221249373655101735362503806152128025385575189215499939176810382299530211458 (-9400744586997992709/2500000000000000000:ℚ) true))))
  (.split 2 true
  (.split 2 false
  (.split 1 true
  (.split 0 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1276293491186184265853028444966365134373782566620462651434564086757089236482408161337009246056683962835441448125670751322634454615403054007627732910871599283943689025092810956802826301123608110337225373414205790206321118700952682172274864269086850 (-235209425505653451927/62500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 878164894814069806310753428618838507822611485218788142362816985473558258494124333583532601997405980030717718904889057934776358347220823511161576570717487145303756609927858702242794558111290459668815279171499140911053398662242138394191422344298787 (-940715645231038394757/250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2388420935161051419124482607888650489037331838825475660415591203066930667193935143725655386467116678720800860209538916680236111356272486618470842466223210254540631308253798719361456441093124614515239250242451853073514487893586686108092210440208676 (-1874815978709085006831/500000000000000000000:ℚ) true)))
  (.split 0 true
  (.split 1 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 540846740737691823732617498996981733781740046942268420553238546207941795677472066608043757594910354523826460332648295123285277327714750841917213343435971868100304694933534855211542332299122506911341041619423106225371072347467886509279569082482981 (-934923592387537039791/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1880388223480220669395210287969781783351695578430004553961582895675643823236023564188137037155489633811659388558623214966552680068185937666511076588464403694166894400666111602138444819136968939418257633210197925076531638267272750228362914471878950 (-373239685808887364403/100000000000000000000:ℚ) true)))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2705428265181014769192033075613763897225946521420997061425512379884676976422224562671885301697712053039950707197123008102740130352363164878043822300558202543660591202799938859085112325342288389752941292588911977714161312750014979429966640047882533 (-373437814040700953097/100000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 487984858162193492281655886878760645212411584658756853614977677934363276163220756042066019640709164532876339592058597950545726018503199887030111400544644889819916997014015561935105296472099183999644563823640803599324201731512816023381330316759170 (-1872691693986842008251/500000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 1924600441083568054138653911036176616994012390789042199222323882566187062216844369147188301460557609218550988191197035578808183707337450261742454567131987733154134301511255533956702923649309456072114175251764056832277822130723798669547014006395010 (-188040684046777429239/50000000000000000000:ℚ) true))))
  (.split 1 true
  (.split 0 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1422028702988608226369909637717327090044238390051320597193883913418676848321894996735564012714078995881323228468507966095390842718750799329234550108544225859401617710996298017792957843252654592527708622184874248133159728783521260047913032034267266 (-468529634462829686031/125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1029097902007717415660461209305803744545969314574060010620048614974832537653534638879532747161184387502103399229947967570339873521825991600922251013613594666222038940411533458178087582850695159326705594973196607566465170117861920639936979093364866 (-1880795875432995707283/500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1982679471920304331730809039031652512928503274231653476432029503865078107262686690098795351587439781159823979139633925056087563408828310899084654861343913527611086718912854680731840513130656123574632614796203786291477358056599510857323196123611428 (-1878026866257446773611/500000000000000000000:ℚ) true)))
  (.split 0 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1359731684178310221424080560200682944744051332602142637810814338378504791931548518222422987302841235094463236325973417074136478271199237630628109867743869792596477443541085413490796766707206492929619175523139392442842503274623941431452519454638371 (-939126101852407068531/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1089679443870500143443822003559259973669545924540474688179485157998481528454452814989513699804550453408965561180773706251061756869082641644966218843412325904458508574107007738329243034628523692209922209761135032462206125998084444196176779102028067 (-941533825451090169093/250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1692688774487065486732004462741945733305102672353398763028776830559942990754642527625954407951994283067105598611568814561698611740780142535083338220610373598588040580957820676776751196287947726913750461016201163028791441898003626312379299614507139 (-940206616017894914169/250000000000000000000:ℚ) true)))))
  (.split 1 true
  (.split 0 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1611243744777880168979101039284970861426568010899921855940599471056385668513165799056749418669394243226519320596110919078737071570851700608293419663998132867921123256311401070800245216410562049302615939132633540036364992045480162630696598140518691 (-929156128093976527233/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 834097055351353650076929007027549252735073707801626345001361158653165018135429727167875388593784923850061694492837762799724862011744863901034731686133875361620354284689659348353840318666675223204608742573826982248089095343321039408104015364501795 (-1874490039752547052647/500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1311591120478330180150896480204177212829095000487639573544470980043539475640444124320313048018766786447225110483513531949618524390727486757609505049277076353290570130728406809697898420155706237446555741897252453200142546120702746961177583328747812 (-1877127602750174276619/500000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1934590090440482663133822914010864764775558966577542674167372855165037440813398823063917218959007616388037633845953845462450249512530882552677376082326329738467443337986007393926324656213806303281022585242838723347211613166916988776905373894213908 (-58176714164130183/15625000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 828148899960979110004902660015538636933460620388278185442230256320048368871898843019193623414314008210895044666988148162895011157578882157717280416864748023034446475870211448186934427495623474408845792174464742170332639948493642592059548405498132 (-939848403278681387061/250000000000000000000:ℚ) true))))))
  (.split 0 true
  (.split 2 true
  (.split 2 false
  (.split 0 true
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 1291012560014276383460985873349487691300042309902700894669724380067447379336941014861902009349584832549353029590820801831635092794775541392237332262405479108696795646685735152269738601302712805487550678247038850836923413818196047881273985536827674 (-375930463425361036581/100000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1218426638652456393060512345405822247853784512818362526503529339427034860536255902446115046089792765520106800977172019429286276326770010199170565043581733228740485570645236619876740970002709207249037491438276386608757587766498713723692933123764507 (-29398047865805114769/7812500000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2238850182478495838634079213325263789569075537918713933986314652912768127124804873829416487542872052246728066972459698255174829732030872466405650162873378239197652295133662678498881210831045445805293935615141855858565600923330367018986184668442909 (-1877540413850571398289/500000000000000000000:ℚ) true)))
  (.split 1 true
  (.split 0 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 763160087074308447564873371440696670057528439217513255175507340025697433539961753733015710705008374795974623869602901501795018786306153911098366053778489989356569571044640529321534985899427684557022428461045371761801514450808529042629492627120415 (-935465314474483388859/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2308023174421799445846512815194303184039257772844531533808492832190347939484216731352764477057870940809160671598471228794043705073358511085919759054632488012187722357292587114335589017339017052644313858202324536870477078832933002311536795336732959 (-465389108031750016239/125000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2081029559173516687287302135021776500389892221433954911946349145775978975513948799777603862440626932978996271193450242380586999091064833086491743392110260444676631382164371974974637476951115532844307376194293431796039311800458602244429295957688608 (-932214354641148689409/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 507851165287703354177220858139221879051394322983774595740560056383192105060185379505930482573498787900790955403664247023493572678898332119482167997500775944274949674410472979782097168068416541708048198749082330015671418528893027871728528400896289 (-936784578149989439007/250000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 2080979340689819488257652921766203257691266710874562699010763983821212653871194945391716605056505640185491484871351868593978527851366316245742742023696438078506059158578507406819916012706278908442166725255290980594154192859479431959817899202302242 (-1881302157064106962119/500000000000000000000:ℚ) true))))
  (.split 0 true
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 1229572693621780269480223487640040638451658202265232043730044223294751799200454743869253738627430377639100754149804436310709776753631862266896073511595199782592386075009461470330750768349906975488799807847621768335704941446144586754490631755702554 (-468814914007723153239/125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 837426816917978490157212632838027721135012239482628752111340172478379700858547201657542767923553002763181128058682124198581552863867438639983108205247864166250274608814382710710834954049557194888044862075698326169705963996465365645119471432941697 (-1881082493752253148147/500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2266732562970377273910616576730143408043638268019778066250975345091442102618616511599584862283285739234538772887464441487329740262085006143905034333438714440701240954079792854123165986160204600204387716531381691560458237772977336972781278559596675 (-1873742117701089814701/500000000000000000000:ℚ) true)))
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 1036040555285052096022326450916135473035928756274819881514727158081471589456553842574381704573342464303547841890770472584608426134563090489344506319534137374427128613711172711047629183702956572665941173777235364513430576770346140780961339539357982 (-1881589435606210981173/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1063245272763260252885838588770556290141927268983667923725785739071415496710232461664145810185955013709236986582060107787053332932720269966066343482065898862968146387386239733809505626757732848009047423040493899645830060959503746869622591571366176 (-75231635196846051483/20000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1456037738491599869235180178204378528096948136206815483716142077916438716379514654598159657537880409837264937297227737821625897152042418110195236493524916753351396297362871016393878527928978157510034607973230831246903973997462534258702777630073122 (-1882098529726673550111/500000000000000000000:ℚ) true)))))
  (.split 0 true
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 1397607021987391869859168921439081106792487269439932813397400663670554614144172778490730015677484234934232601077987547592345665051084668686499994911876453034979178409220311871896668826483852205812668849848607329901175165794340664824616750419755138 (-1859368941925208987289/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 677252905456820599873483381406816918044496716721666760326295905760917702417770047725330376398299719498827133498173399197746507596471432278704710298777032709996749292209102093218243927100616696594525281619463786747364539263254741426869377098330241 (-1878613130029334638131/500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1345944288038694192267007690224954966308838002409454889920942133966997788426000416617936583445640857884897337293801466163337319269804994800210448861210810466237281341357315103302358099584063607537953305652037653600509925145326514609529821957165186 (-468840017501176471179/125000000000000000000:ℚ) true)))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 1967881741359449209112398560950771629912485841814983162277099258284429557032265739108812799377027947330147281742815493836518646904393142301308879664230523173891058109562214909637809473546005072121055434231396193103038900312560112062120637337862430 (-930462556452252711/250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 683171601767805164389135584084886382663849850861853261876809675073496081610539232025978051127935028177859744460295932548107484400099983383919579035040440438599463783389633626152488692700467655050838262152958462384339822032764100849253947780104322 (-468782708361999932217/125000000000000000000:ℚ) true)))))
  (.split 2 true
  (.split 2 false
  (.split 0 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1161713352615616930808000576850170415443200591126854255446062701646084514392084302272513176981659689700940955059390375118773660127905923147384747855303908169719378933349935432487304423751023976824066179343787883835560761105153095948227470631800962 (-1882798078280693096163/500000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2679642402195783976222212023631541336637166333185763565275735352366395962145220559779682702457668212009534971124299975672261882936134915353953276197513046517265349437079618673211160658999630337810324742454082911999920386339307060230513404432777509 (-930227306320690743/250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 183893862802688744459304544621805207902078719922060505082968719286013591085194175246783839091895115818586247340341630564421912570111109935663658694800597993131324858564668961602822516652804093969521028832871116462363102329037199600913328981692710 (-187274493713428050567/50000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 910273884813798571958188716628218220601716226667163822637723383327972532350178353577110839896882729040329285598366729598419832726005628562500147051996316645810418768405221167234078699158361671652584692089385477819185936411274873366952339765625124 (-376610823289863722499/100000000000000000000:ℚ) true)))
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 728324295922433714829311319730372099825719116122925484752437766201859359446450910768152403123222842303119600056126505891345022178649222798483543569651534796335779433010037009870131991427406705472467609292847706106047622818974175087439457697038633 (-941086463755159491/250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2158823434229797826107409677554277500882745091148444528708487606429326989382673973843514583431933686160468539848246222534167978619364075466056422292154593329151454554122457923983497218956202584531646022891745126612928637400884899639977310469128490 (-941101501113227055273/250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1040696209846565094021586651995635132407883051179095344531410937719693328721694962136952601497235258163405359479915022822994373987888117979420058642058013272558801293379928127087244882240375708328810621542549774647330416453842883467593018888847636 (-939286326214951834797/250000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 12 6097610454803924683878373739194154093344975536753010252340953080290021133886583851406476077522487431263455383173749599081822925586671065342865402690422064777023205331884883991152460052 (-940612960477041587253/250000000000000000000:ℚ) true))))))

private theorem cap_checked : ∀ j,ClippedCapPowers.Valid (model.capPower j) (model.caps j) (31/10:ℚ) := by
  decide +kernel

private def supportIndex {n : ℕ} (start : ℕ) (bound : start+n≤648) (j : Fin n) :
    Fin 648 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le bound⟩

private theorem supportThrough32 : ∀ j : Fin 32,((model.core.support (supportIndex 0 (by decide) j)).witness).Valid supportGrid310SharedP497D160N64 (497/337:ℚ) := by
  have packed : ∀ j : Fin 32,((model.core.support (supportIndex 0 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem supportThrough64 : ∀ j : Fin 32,((model.core.support (supportIndex 32 (by decide) j)).witness).Valid supportGrid310SharedP497D160N64 (497/337:ℚ) := by
  have packed : ∀ j : Fin 32,((model.core.support (supportIndex 32 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem supportThrough96 : ∀ j : Fin 32,((model.core.support (supportIndex 64 (by decide) j)).witness).Valid supportGrid310SharedP497D160N64 (497/337:ℚ) := by
  have packed : ∀ j : Fin 32,((model.core.support (supportIndex 64 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem supportThrough128 : ∀ j : Fin 32,((model.core.support (supportIndex 96 (by decide) j)).witness).Valid supportGrid310SharedP497D160N64 (497/337:ℚ) := by
  have packed : ∀ j : Fin 32,((model.core.support (supportIndex 96 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem supportThrough160 : ∀ j : Fin 32,((model.core.support (supportIndex 128 (by decide) j)).witness).Valid supportGrid310SharedP497D160N64 (497/337:ℚ) := by
  have packed : ∀ j : Fin 32,((model.core.support (supportIndex 128 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem supportThrough192 : ∀ j : Fin 32,((model.core.support (supportIndex 160 (by decide) j)).witness).Valid supportGrid310SharedP497D160N64 (497/337:ℚ) := by
  have packed : ∀ j : Fin 32,((model.core.support (supportIndex 160 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem supportThrough224 : ∀ j : Fin 32,((model.core.support (supportIndex 192 (by decide) j)).witness).Valid supportGrid310SharedP497D160N64 (497/337:ℚ) := by
  have packed : ∀ j : Fin 32,((model.core.support (supportIndex 192 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem supportThrough256 : ∀ j : Fin 32,((model.core.support (supportIndex 224 (by decide) j)).witness).Valid supportGrid310SharedP497D160N64 (497/337:ℚ) := by
  have packed : ∀ j : Fin 32,((model.core.support (supportIndex 224 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem supportThrough288 : ∀ j : Fin 32,((model.core.support (supportIndex 256 (by decide) j)).witness).Valid supportGrid310SharedP497D160N64 (497/337:ℚ) := by
  have packed : ∀ j : Fin 32,((model.core.support (supportIndex 256 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem supportThrough320 : ∀ j : Fin 32,((model.core.support (supportIndex 288 (by decide) j)).witness).Valid supportGrid310SharedP497D160N64 (497/337:ℚ) := by
  have packed : ∀ j : Fin 32,((model.core.support (supportIndex 288 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem supportThrough352 : ∀ j : Fin 32,((model.core.support (supportIndex 320 (by decide) j)).witness).Valid supportGrid310SharedP497D160N64 (497/337:ℚ) := by
  have packed : ∀ j : Fin 32,((model.core.support (supportIndex 320 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem supportThrough384 : ∀ j : Fin 32,((model.core.support (supportIndex 352 (by decide) j)).witness).Valid supportGrid310SharedP497D160N64 (497/337:ℚ) := by
  have packed : ∀ j : Fin 32,((model.core.support (supportIndex 352 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem supportThrough416 : ∀ j : Fin 32,((model.core.support (supportIndex 384 (by decide) j)).witness).Valid supportGrid310SharedP497D160N64 (497/337:ℚ) := by
  have packed : ∀ j : Fin 32,((model.core.support (supportIndex 384 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem supportThrough448 : ∀ j : Fin 32,((model.core.support (supportIndex 416 (by decide) j)).witness).Valid supportGrid310SharedP497D160N64 (497/337:ℚ) := by
  have packed : ∀ j : Fin 32,((model.core.support (supportIndex 416 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem supportThrough480 : ∀ j : Fin 32,((model.core.support (supportIndex 448 (by decide) j)).witness).Valid supportGrid310SharedP497D160N64 (497/337:ℚ) := by
  have packed : ∀ j : Fin 32,((model.core.support (supportIndex 448 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem supportThrough512 : ∀ j : Fin 32,((model.core.support (supportIndex 480 (by decide) j)).witness).Valid supportGrid310SharedP497D160N64 (497/337:ℚ) := by
  have packed : ∀ j : Fin 32,((model.core.support (supportIndex 480 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem supportThrough544 : ∀ j : Fin 32,((model.core.support (supportIndex 512 (by decide) j)).witness).Valid supportGrid310SharedP497D160N64 (497/337:ℚ) := by
  have packed : ∀ j : Fin 32,((model.core.support (supportIndex 512 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem supportThrough576 : ∀ j : Fin 32,((model.core.support (supportIndex 544 (by decide) j)).witness).Valid supportGrid310SharedP497D160N64 (497/337:ℚ) := by
  have packed : ∀ j : Fin 32,((model.core.support (supportIndex 544 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem supportThrough608 : ∀ j : Fin 32,((model.core.support (supportIndex 576 (by decide) j)).witness).Valid supportGrid310SharedP497D160N64 (497/337:ℚ) := by
  have packed : ∀ j : Fin 32,((model.core.support (supportIndex 576 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem supportThrough640 : ∀ j : Fin 32,((model.core.support (supportIndex 608 (by decide) j)).witness).Valid supportGrid310SharedP497D160N64 (497/337:ℚ) := by
  have packed : ∀ j : Fin 32,((model.core.support (supportIndex 608 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem supportThrough648 : ∀ j : Fin 8,((model.core.support (supportIndex 640 (by decide) j)).witness).Valid supportGrid310SharedP497D160N64 (497/337:ℚ) := by
  have packed : ∀ j : Fin 8,((model.core.support (supportIndex 640 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem support_checked : ∀ j,((model.core.support j).witness).Valid supportGrid310SharedP497D160N64 (497/337:ℚ) := by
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
  by_cases h544 : j.val<544
  · let offset : Fin 32 := ⟨j.val-512,by omega⟩
    have atIndex : supportIndex 512 (by decide) offset=j := by
      apply Fin.ext
      change 512+(j.val-512)=j.val
      omega
    have valid := supportThrough544 offset
    rwa [atIndex] at valid
  by_cases h576 : j.val<576
  · let offset : Fin 32 := ⟨j.val-544,by omega⟩
    have atIndex : supportIndex 544 (by decide) offset=j := by
      apply Fin.ext
      change 544+(j.val-544)=j.val
      omega
    have valid := supportThrough576 offset
    rwa [atIndex] at valid
  by_cases h608 : j.val<608
  · let offset : Fin 32 := ⟨j.val-576,by omega⟩
    have atIndex : supportIndex 576 (by decide) offset=j := by
      apply Fin.ext
      change 576+(j.val-576)=j.val
      omega
    have valid := supportThrough608 offset
    rwa [atIndex] at valid
  by_cases h640 : j.val<640
  · let offset : Fin 32 := ⟨j.val-608,by omega⟩
    have atIndex : supportIndex 608 (by decide) offset=j := by
      apply Fin.ext
      change 608+(j.val-608)=j.val
      omega
    have valid := supportThrough640 offset
    rwa [atIndex] at valid
  by_cases h648 : j.val<648
  · let offset : Fin 8 := ⟨j.val-640,by omega⟩
    have atIndex : supportIndex 640 (by decide) offset=j := by
      apply Fin.ext
      change 640+(j.val-640)=j.val
      omega
    have valid := supportThrough648 offset
    rwa [atIndex] at valid
  omega

private def packedTree0 : ClippedChartTree 648 43 4 :=
  .split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 1061118098018377198899970623751319506978684090932574562483651339821433716496584013349184368081480309831179057079710334120461237968039920723055934249208519015867206413565705237745751794720727437524556561458017128646291935801789160461249873537040640 (-186996150236156632893/50000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1160942389493746434310220117089211069640547639835367840822845741281172153281525081252970811896563078056008523258230752726941514119588993760262154119615154042158544562554162472159482607552315278262805077548969367377166638062962165723963813883154562 (-938424640688790835641/250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 847111795318559899324437191827106175387816052290103336781456694776261230037489384106598132341915911517396033992978259970047059004666430324332603960573533381793837284292114821250670364375752967923378735231850462089827960365185234234115622518862081 (-469257546727429035861/125000000000000000000:ℚ) true))

private theorem packedTree0OK : packedTree0.checkList model ((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 2 false false).bisect 0 true false)=true := by
  decide +kernel

private def packedTree1 : ClippedChartTree 648 43 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 2012791287409660062104374557086518981700719242496482557971504559692718334619025016509498686580950134997055113341567570859458007969747163584921066097329682718538944565516675548320603492577779720905621072361006146536495468491222377174758737389191428 (-925438612710675853143/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 213442752011093954115373849973606775548278956255266018867804739904407851237507190536262172088353216797395255708144288735125496093461281805328682061463976007368037212192809937146841390384541147960955412075149455749890670408445178927695175773749508 (-938141331124452999/250000000000000000:ℚ) true))

private theorem packedTree1OK : packedTree1.checkList model ((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 2 false false).bisect 0 true true)=true := by
  decide +kernel

private def packedTree2 : ClippedChartTree 648 43 4 :=
  .split 0 true packedTree0 packedTree1

private theorem packedTree2OK : packedTree2.checkList model (((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree0OK,packedTree1OK⟩

private def packedTree3 : ClippedChartTree 648 43 4 :=
  .split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 361037714713937744003723878372834902823477245826490808366805152391205284978647409220963072739066210659329445261760951477146141166744394789361541626618444361647420095238955638122748464243936563609620865810919132509613053532340213980519360144244997 (-374714448261944042361/100000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 792779693701406063214593307092977384812075065334068353761177213236440273437081406166047873442535472724464412697888929601939365014387923152384662903607271661612236696043800787293851627732891110830601272908881838521195425539319523551772711514616072 (-1881571241552216690337/500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 799438409379783465234141701285297449060007041210299170485819324565530779504843744853425119608243110134887471146267948392001883850419331387320970454405278679493365078080096458208879857617758588246613635161286756285077717822781169372819902510825730 (-18829631800179140229/5000000000000000000:ℚ) true))

private theorem packedTree3OK : packedTree3.checkList model (((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 2 false true)=true := by
  decide +kernel

private def packedTree4 : ClippedChartTree 648 43 4 :=
  .split 2 false packedTree2 packedTree3

private theorem packedTree4OK : packedTree4.checkList model ((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree2OK,packedTree3OK⟩

private def packedTree5 : ClippedChartTree 648 43 4 :=
  .leaf (decodeClippedLeaf 12 6802961673251677419205427102023748699014892980299089240360432121859354762533196024119231949358813433629299480690681978237921161477220528608015643481525172674469339913751594838385393922 (-14699492601443019993/3906250000000000000:ℚ) true)

private theorem packedTree5OK : packedTree5.checkList model ((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree6 : ClippedChartTree 648 43 4 :=
  .split 2 true packedTree4 packedTree5

private theorem packedTree6OK : packedTree6.checkList model (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree4OK,packedTree5OK⟩

private def packedTree7 : ClippedChartTree 648 43 4 :=
  .leaf (decodeClippedLeaf 16 909228543316788208608670647681257914192713292069761523588024047787664231871625554419983493466738142386542397267133225502684142016428685605905755806270126188384773777633195813753556310630314181236224752169239369215604064937415087474776760461164802 (-1878998474380656512883/500000000000000000000:ℚ) true)

private theorem packedTree7OK : packedTree7.checkList model (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree8 : ClippedChartTree 648 43 4 :=
  .split 1 true packedTree6 packedTree7

private theorem packedTree8OK : packedTree8.checkList model ((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 0 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree6OK,packedTree7OK⟩

private def packedTree9 : ClippedChartTree 648 43 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 3153943790755980848407045845364099803854594032924459133037308274946709077135759530817763085961970890420842394953701166524165474220622807860957606029885928737553775524040287624241829502560673127222309900940341643872271291844679963474015981529280640 (-1857794580740791173/500000000000000000:ℚ) true))
  (.split 2 true
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 2885051993334942787651094710116276284996698653362590180816415435850288538320162139677822740431730275136433118015899778213487439102968368589590970908509748537480663704762068344248470600398835397902873841763463448309068988358496766299512363633578114 (-1882251304702888767/500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2108611931109781086831360964213844560103798847246116071703384956460577532291623512205268434404444356735303844345679047574331269983003653354961660280192492505039987795350872711096029900878894965744666137670716819873244033770745353045621715954266380 (-1875858394256673732567/500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2048111030546545946121489221345216671194200811908156066768441729189288093895422627619995123521256634448218885731309402389999956341875046575757815375740103712252854161950260690080918684623831089980315677314797886776077685065255630631914439668494466 (-116603122672376217093/31250000000000000000:ℚ) true)))

private theorem packedTree9OK : packedTree9.checkList model (((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 0 false true).bisect 2 false false).bisect 1 true false).bisect 0 false false)=true := by
  decide +kernel

private def packedTree10 : ClippedChartTree 648 43 4 :=
  .leaf (decodeClippedLeaf 16 3238757808710446637531765773618159578416673088870208155506753185704673329585624165124760787338754254735498873281840228849239757992230281667481078052389529555393934950720555399794888413618149743194269732349897783690194163313051006447628295694352655 (-1871556981748652193/500000000000000000:ℚ) true)

private theorem packedTree10OK : packedTree10.checkList model (((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 0 false true).bisect 2 false false).bisect 1 true false).bisect 0 false true)=true := by
  decide +kernel

private def packedTree11 : ClippedChartTree 648 43 4 :=
  .split 0 false packedTree9 packedTree10

private theorem packedTree11OK : packedTree11.checkList model ((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 0 false true).bisect 2 false false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree9OK,packedTree10OK⟩

private def packedTree12 : ClippedChartTree 648 43 4 :=
  .split 0 false
  (.leaf (decodeClippedLeaf 16 1103640963746382212560727330388238165036192490979790988070214565825731194122462153845819909969691812998683955253379143364205114919459864976251795971907188519394153192595866250738439290957975588035192092781033952897489600341304279940917916021121292 (-74756845859147827797/20000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3195325462279501854783631600038784420560833053127621919523245254906097802556072557523660248746526380380348953564675753737293329025389376346603688858014850155321851127940248084790912359867463682172662068475266869896918910561711694768708463782613263 (-1840135507448310079707/500000000000000000000:ℚ) true))

private theorem packedTree12OK : packedTree12.checkList model ((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 0 false true).bisect 2 false false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree13 : ClippedChartTree 648 43 4 :=
  .split 1 true packedTree11 packedTree12

private theorem packedTree13OK : packedTree13.checkList model (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 0 false true).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree11OK,packedTree12OK⟩

private def packedTree14 : ClippedChartTree 648 43 4 :=
  .split 0 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2171730704558137328884600709712237171708711234219874094388767005895637853728944811237945937269005432807685089768248437460566433669490054149145906304367276369023529510661054727962599164274155868888201033277341569731105039250103680807689331248980096 (-1849889592731982152013/500000000000000000000:ℚ) true))
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 1245626120697458325376843347353896272082945916774988952048545004149868934619260473678988465881809431682760985915608354982739276325130423540034058633204400647126797807472800192991752298118969977985041898125070604965968312646849330430786605682065538 (-74741232360911361819/20000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1062521584821841659691498121857825472568802660673674800041506096982404659759981310016612938932471963360133344929710930471399978138353796082785562748673707344156999553506178752800947548727022772485341609090740388533240469946448678922484724635488530 (-375793197709102722657/100000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 2719502620363627747022226007835956017354961022112790649752832605176416994397070080307200352244697742768693176776066878618959745987459009970784525755637997437560715739245538630665492110504962514303205599219517933533020958939301769610617326442168450 (-187179014656724080653/50000000000000000000:ℚ) true))

private theorem packedTree14OK : packedTree14.checkList model (((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 0 false true).bisect 2 false true).bisect 2 true false).bisect 1 true false)=true := by
  decide +kernel

private def packedTree15 : ClippedChartTree 648 43 4 :=
  .split 0 false
  (.leaf (decodeClippedLeaf 16 536635993811053810065154589030856935501262540927895317437682934425291255020131448935051673647268381125533151871522770296631282313986766987464960470301164920727722825368306833849067707496817538904035262624380598290545947024846852512848080626327820 (-37323998507850818127/10000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2578276262617468816236067473468835848773185002039152444173182280495839839310505558683467139905433445639950763319272059345674868983635537030076262749152364302912667234349295238898704280138346791698064757053606923413885928469646806942106982362579074 (-371875575045226160577/100000000000000000000:ℚ) true))

private theorem packedTree15OK : packedTree15.checkList model (((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 0 false true).bisect 2 false true).bisect 2 true false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree16 : ClippedChartTree 648 43 4 :=
  .split 1 true packedTree14 packedTree15

private theorem packedTree16OK : packedTree16.checkList model ((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 0 false true).bisect 2 false true).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree14OK,packedTree15OK⟩

private def packedTree17 : ClippedChartTree 648 43 4 :=
  .split 1 true
  (.split 0 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 1420864092592815573682578823948986839869917732097014115647622487130674939161535783081975576794325161038511035447653120158921417109969689887367371434157026568485410519922340261121615025227133265384367543860131118251088793290462631782990889302564994 (-935983109459506997259/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2616374275642903783182215975604284139188940570116041741228765226057158001638885956421001537098373850869106312159569625889434022881096935699274474740388237508087751017663675517998573997976064792468462179488005865598597056186660486508080677981880450 (-232480380185726517/62500000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1913828289814181765737871727202756357229135913580195915985315174423924607732041858936875132052943543598872009766608389908273102339717576113643175511343514764744307861426339517859838378631935394502222294434793764347722204751865156630450993415032962 (-2894078050756609251/781250000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1245472808459364750764576820157147364237220383499331718762752720702245395331794793331278270440378028346535091833065275144561426618107033243970847761759745974794705749963851427838517635334253210879304570025031820968812406391774239158273525136711810 (-468853689047773923207/125000000000000000000:ℚ) true))

private theorem packedTree17OK : packedTree17.checkList model ((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 0 false true).bisect 2 false true).bisect 2 true true)=true := by
  decide +kernel

private def packedTree18 : ClippedChartTree 648 43 4 :=
  .split 2 true packedTree16 packedTree17

private theorem packedTree18OK : packedTree18.checkList model (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 0 false true).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree16OK,packedTree17OK⟩

private def packedTree19 : ClippedChartTree 648 43 4 :=
  .split 2 false packedTree13 packedTree18

private theorem packedTree19OK : packedTree19.checkList model ((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree13OK,packedTree18OK⟩

private def packedTree20 : ClippedChartTree 648 43 4 :=
  .split 0 false packedTree8 packedTree19

private theorem packedTree20OK : packedTree20.checkList model (((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree8OK,packedTree19OK⟩

private def packedTree21 : ClippedChartTree 648 43 4 :=
  .split 2 false
  (.leaf (decodeClippedLeaf 16 2385897690777628561109579519790728167655269642405503602334149475810129595847706042838251657781237988877303131148386907995776911066305861882782393729199242111929233835713188220036432604104188777987872113954831954855258602746816095674952528229728521 (-1876731424389793637973/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1737261976512386498744415578636790770540341522953589819626161748860756286328983677336367489970501963376224704132442239892478619056523895959571089782840985484158134446087034079672308624793459829011126538916620225651655380652539561192776994977120521 (-233179152269642495109/62500000000000000000:ℚ) true))

private theorem packedTree21OK : packedTree21.checkList model (((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true true)=true := by
  decide +kernel

private def packedTree22 : ClippedChartTree 648 43 4 :=
  .split 0 true packedTree20 packedTree21

private theorem packedTree22OK : packedTree22.checkList model ((tailRatioRanges (1:ℚ)).bisect 1 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree20OK,packedTree21OK⟩

private def packedTree23 : ClippedChartTree 648 43 4 :=
  .split 0 false
  (.leaf (decodeClippedLeaf 16 3005059374715246451877491024351303485385829382352482814675943747101693671152857857710544154065568273468877715717740926158098894929195645289745665846894221244971672409005914847156908609548831526924659163757503248219547735564755080338157914029428865 (-1858592192513882901/500000000000000000:ℚ) true))
  (.split 2 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2891691173814786778723077416528512854533023929458520646936971712056901840425207184164295441421310429532921464624873470028215099003433862315568329534918703040962622416757298067793776056835013729809624422211825305714418351256068152009368621428097154 (-1880695035815236239/500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1525795093340378472970120033971444129591632370144557519040462736227241085301934164686438817786246832956083014268933493436562070332909416617503021718508935307509677117418234542710798069150475030683669043385724659020292588971057329590065126969344270 (-1878194279527739509311/500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2121506855192646777449500713098823715884017889034519662773400320619050321451282453465695298358528112536881917679201146066498519515731257725704636218197961130304323410919627671711801086592752252663077312307749778305068679751540467988621919879332102 (-116454857833936894617/31250000000000000000:ℚ) true)))

private theorem packedTree23OK : packedTree23.checkList model (((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false false).bisect 1 true false).bisect 2 false false).bisect 0 true false).bisect 1 false false)=true := by
  decide +kernel

private def packedTree24 : ClippedChartTree 648 43 4 :=
  .leaf (decodeClippedLeaf 16 3255328579937163472925587112089130347302698345610055185192918443185705127570565427176269192785582489212049073638001642145280361889075977322790973223890514310961597727586448503258951999084985795918499637838112993764309290410786431615649354743414913 (-9373451695057477821/2500000000000000000:ℚ) true)

private theorem packedTree24OK : packedTree24.checkList model (((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false false).bisect 1 true false).bisect 2 false false).bisect 0 true false).bisect 1 false true)=true := by
  decide +kernel

private def packedTree25 : ClippedChartTree 648 43 4 :=
  .split 1 false packedTree23 packedTree24

private theorem packedTree25OK : packedTree25.checkList model ((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false false).bisect 1 true false).bisect 2 false false).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree23OK,packedTree24OK⟩

private def packedTree26 : ClippedChartTree 648 43 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 912906448168217012880389763243934980999564749813666163842210802449010543021347187987157930435704978579383347935898687610902230936053629897654923994079715944565529957652683036749291266858576511566441525834832753560752674560213495306615251666473090 (-233430774651221714133/62500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3191440301995094201329071026408794188453179375546663170227531665135266050315732167687172675221222379257193183094606010035357603448971624380706372863246025022500977924620600049913335644356811656793157436655556257671935738018182540595600238364176513 (-588127397788670397/160000000000000000:ℚ) true))

private theorem packedTree26OK : packedTree26.checkList model ((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false false).bisect 1 true false).bisect 2 false false).bisect 0 true true)=true := by
  decide +kernel

private def packedTree27 : ClippedChartTree 648 43 4 :=
  .split 0 true packedTree25 packedTree26

private theorem packedTree27OK : packedTree27.checkList model (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false false).bisect 1 true false).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree25OK,packedTree26OK⟩

private def packedTree28 : ClippedChartTree 648 43 4 :=
  .split 1 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2400301852205354660563073257070958004213215675574151248263421667112827311177503115952774584237409261525720175231235369472425372132305463156429614080914690262978910219035040982159729959393385857747786875289532840360828478545240095384802717860974721 (-462591932781737048109/125000000000000000000:ℚ) true))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 1388119244904276214990196660988538471937728561771118970479050852478206595277581243016763162018169114771298560165131864304814127735493356496293106418495274256367219403633665009521096105608473519693825208206729589018093957916540496181051611690442883 (-1866607467957794927169/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 958625272376355779058036285231711508011809535569060266803902990718620937026635037830798416212483675438354407462579066528243193347757276528066865011693928484709142388076723727870282023698907954248213020928050690291454712369325861021346091044339982 (-940163656163714993121/250000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 2574387039011765505382823884691583199738776345500489599968886396176366500012853625105907309018600245074100062847136346028231134201342539098751817284709868268345118623216503375689496353003976609517930818426948835669459149924200137254421292911734913 (-374263802709031824579/100000000000000000000:ℚ) true))

private theorem packedTree28OK : packedTree28.checkList model (((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false false).bisect 1 true false).bisect 2 false true).bisect 2 true false).bisect 0 true false)=true := by
  decide +kernel

private def packedTree29 : ClippedChartTree 648 43 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 506949316335656870087782706843552136167139492994539570857233119035861121318433983641975519792636659258000043397661838117683158796849581838167688423392734843340181241277796476938096684410793552446680964794301093492671062912151498184722529781784706 (-934052617649616458451/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2480221521519156473977780302087960153424415309266510829524639085833281776671380804247679290371120428527823750746450481969995241060055314157620225402601568620258030952268166972828929953234285920558484472168741665645784181574453560911558321579769986 (-929033889098491240731/250000000000000000000:ℚ) true))

private theorem packedTree29OK : packedTree29.checkList model (((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false false).bisect 1 true false).bisect 2 false true).bisect 2 true false).bisect 0 true true)=true := by
  decide +kernel

private def packedTree30 : ClippedChartTree 648 43 4 :=
  .split 0 true packedTree28 packedTree29

private theorem packedTree30OK : packedTree30.checkList model ((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false false).bisect 1 true false).bisect 2 false true).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree28OK,packedTree29OK⟩

private def packedTree31 : ClippedChartTree 648 43 4 :=
  .split 0 true
  (.split 1 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1445673664496119893249543346791046410960456693108809688690268435747781537599778044017109400586299619876308975165591820534943490776205355707109091196746279090673729340173915964222610365873672605949784060904869630373642567694360157249674892892078338 (-468067248531443752737/125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2715395488130013218930162892169595927120360888567651662443057700125164514718191825593935287516603091770272504131967969976556939449517062143155059879958497491573340694290743713542697529159193476624432396266570660345625469287066079516370204371792001 (-929632413677955407367/250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1855523510223188190679640463069340151493579126882427223737427510254415747158304086950659529979206646841601348837073751031837105982034439083334759437372785251215862210500123004324669199467632271806201382404916513198381575943237722890763847455375618 (-925617411940914597417/250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1317211761753551595391509449728243098643601574333259119061569326908753485810581493936099469208351100471584048137795485194155390563886706529807179052784712758515102960223787985970680990490969730070074676611411541176193809352647528389370595190411394 (-1876701266456154045477/500000000000000000000:ℚ) true))

private theorem packedTree31OK : packedTree31.checkList model ((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false false).bisect 1 true false).bisect 2 false true).bisect 2 true true)=true := by
  decide +kernel

private def packedTree32 : ClippedChartTree 648 43 4 :=
  .split 2 true packedTree30 packedTree31

private theorem packedTree32OK : packedTree32.checkList model (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false false).bisect 1 true false).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree30OK,packedTree31OK⟩

private def packedTree33 : ClippedChartTree 648 43 4 :=
  .split 2 false packedTree27 packedTree32

private theorem packedTree33OK : packedTree33.checkList model ((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree27OK,packedTree32OK⟩

private def packedTree34 : ClippedChartTree 648 43 4 :=
  .split 2 false
  (.leaf (decodeClippedLeaf 16 1955410418521591212906684547984035260554339901784261531577564377069364500356172836610647032981696635062886583425181060637337352694590062270011302015905451116880921475764635271025246247733116317489018212480203655648471654834139020920820154869694593 (-1878575672425765206123/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1506389374102432857115053613283961652523169687120272448323957410416250481211542077935118918728102005739571741190413993434754769591302415127595297523164659098625633316522057439605970556152515930121809832602730002464504839536753964059128788764492045 (-933609227924058680259/250000000000000000000:ℚ) true))

private theorem packedTree34OK : packedTree34.checkList model ((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree35 : ClippedChartTree 648 43 4 :=
  .split 1 true packedTree33 packedTree34

private theorem packedTree35OK : packedTree35.checkList model (((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree33OK,packedTree34OK⟩

private def packedTree36 : ClippedChartTree 648 43 4 :=
  .split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 176074287486636935821385120575102808114011764208447880176568877472122600415771954645557641781811662565978629147904396241424218278839564206034735702774911811683871727315952671343321133212865838866484882178639899044556461678663779947638382605799692 (-75265851649665177927/20000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2335800377404774472505212707862498087978963316014397769400005665988888529916604889521786100908259356924048418460146223606554605474863918071017810812924156856770387812889965377074906070804919339933024331913609384800790659446407368046129850212491532 (-939738100563727346637/250000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 289725774812768731506742295226946630073027677581146794414649878439124863914450752190513579823671645627387025245142030312100720908773927534249635578649221649844651125661416415784866718472253779779314197975784316833282519395654626622081398495494272 (-234542200522118428389/62500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1400823166839344098147308555590605809030004117677628548067769069074291386362601219490507577771755722946113564041951132471878829228994152748614958356668056669176930762624306079368818474922753561307031294115679147993551676546157186912215485576220940 (-1879787636429927860059/500000000000000000000:ℚ) true)))

private theorem packedTree36OK : packedTree36.checkList model ((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false)=true := by
  decide +kernel

private def packedTree37 : ClippedChartTree 648 43 4 :=
  .split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2899066935467081166968681036460999976283146010002473494789757010519751673336246965992476985573858394133772469396128523326042917805184410093107248133236779990065145236313899654809215207444540540243124186968941527512537358822491649476332036053434639 (-935872570207847325153/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 648529052799827355860668322485495761407196010588678448651855413814602761100610160586040864883698785112764403631329570430224976571992428741571400986976177644619906052216216796215610676602978078605620222687347359422123307617687455302851648574439695 (-1875444143418913446897/500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1675730737484614411830670674649225326588579685332240867089956932670687024208730590345447124307908010762014757185062373717322693235559579844006217214696514649355345970084701732471720713682888077884184338063564570329656296586906581673919598861123855 (-235343698440268173867/62500000000000000000:ℚ) true))

private theorem packedTree37OK : packedTree37.checkList model ((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false true)=true := by
  decide +kernel

private def packedTree38 : ClippedChartTree 648 43 4 :=
  .split 0 false packedTree36 packedTree37

private theorem packedTree38OK : packedTree38.checkList model (((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree36OK,packedTree37OK⟩

private def packedTree39 : ClippedChartTree 648 43 4 :=
  .split 1 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 452849371017877918289295931667886800182146481107339332059665263075999937481969185167877652268262214105346355347112613158993382328604092820481105573515861294726793873930905786834401101438145074738459492343954797233319432576742876513916019607310618 (-29200461695883809103/7812500000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1477075089604953639967199356667215114338859275931807626537637596308699820626881246296609859720223315639586570856740696258489123203288724080365647825183620502065489490846473713195945562751731707716145416375407968577755054845631426407395605916582165 (-1868423693983199197929/500000000000000000000:ℚ) true)))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 1914024162738147543018028161295968508175187546655766440552199071031874950795935248908616052421141419718856051651035520679927604693902912617098454711907759820762319460569172414909944485929412328947915591916813517521805750150463631782522747789148442 (-1861929516034169101137/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 684688184347315149735695444911784368134482739547409794871744323889747976006797978422438816058930950062058258192833935453129412802082566173938297047138582927595219649029955145494194490706708634045838618402632240721423763805654303729509353050615937 (-936232096528389888627/250000000000000000000:ℚ) true)))

private theorem packedTree39OK : packedTree39.checkList model (((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 true true).bisect 2 false false).bisect 0 true false)=true := by
  decide +kernel

private def packedTree40 : ClippedChartTree 648 43 4 :=
  .split 1 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 12 5994793880293114058296114750318072728695212652282277040247331715779291148697670966624945713454732134004907653593585940025444365078160669473096835605185675851944614203217326458322190622 (-934970252653072885797/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2892204871395431741558975371835567188413306958195948346569719460341111289978187139395193276772463077319426113660928810313339970829343306734407488435208519573657226857283858219505282099477958288916149934164998389043634604778980045793500360695775520 (-466078687522378119/125000000000000000:ℚ) true)))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2884015507794600321256911729845925919935914861723727005719443449151974820523485627490467596552157503301868986953516502876377578417193587065589238248226080170197665136367813052049732083884915343634113680431330710480792645763669558715652346013520158 (-466002636620709876057/125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 12 516605212046850616045518522323917482784651668309161824994602961446058419883553406619646489918473837271214235659293473648748378913615162645303868183416667440469894690679219717332975746 (-1860069796929457158957/500000000000000000000:ℚ) true)))

private theorem packedTree40OK : packedTree40.checkList model (((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 true true).bisect 2 false false).bisect 0 true true)=true := by
  decide +kernel

private def packedTree41 : ClippedChartTree 648 43 4 :=
  .split 0 true packedTree39 packedTree40

private theorem packedTree41OK : packedTree41.checkList model ((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 true true).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree39OK,packedTree40OK⟩

private def packedTree42 : ClippedChartTree 648 43 4 :=
  .split 1 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 938083490179408677447086129842186225524751676834769165815707152373048267714675318761092848044890782857431598221783220409598557417850496490908698101501405181625911769449379882493051771555204660142552337293392607997697583635010462936364629688848666 (-465557196605011886577/125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1264850943996980096284509592139343160274487821278942594260596393368640488493111150297931124732236077450152069285329893851694847572800985755479464198609087157454743691855487946479970764188193036345567910747521577925576754989833163867498833365962882 (-374263754203292224989/100000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1310948855244400669490868239796335706297612224371449397354659974992380969949154154501372188290193667489774383233999940279960442905851904329089839277878240204690366342811201078464617447790535474245320608385940072693982018263291892116813180098793756 (-938576093040679583469/250000000000000000000:ℚ) true))

private theorem packedTree42OK : packedTree42.checkList model (((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 true true).bisect 2 false true).bisect 0 true false)=true := by
  decide +kernel

private def packedTree43 : ClippedChartTree 648 43 4 :=
  .split 1 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 11 1371430777781856622475238267422106497290502781808117187358700423402562065670534742282491771588119921842051645239961274968177939859649132573578942959270142665209409339678 (-372648796182741541143/100000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1515059980807412612880921881598480163994588546905838494124462152316573340480528944193030314877946373420498958726610293934641926670853389423163927730669163983606948115678926025341606491271539682009834561898926975821381946264579664285903532136558722 (-1860913108488828262377/500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1388354891492457076790560064485117066163492145688706018178556080680868649395680328814784102965708938378978457370665583533240793913928368662426307309808542929942510297878898297501123368684050239554575944267638703022835679060104259406842593554628898 (-7522619584580481657/2000000000000000000:ℚ) true))

private theorem packedTree43OK : packedTree43.checkList model (((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 true true).bisect 2 false true).bisect 0 true true)=true := by
  decide +kernel

private def packedTree44 : ClippedChartTree 648 43 4 :=
  .split 0 true packedTree42 packedTree43

private theorem packedTree44OK : packedTree44.checkList model ((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 true true).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree42OK,packedTree43OK⟩

private def packedTree45 : ClippedChartTree 648 43 4 :=
  .split 2 false packedTree41 packedTree44

private theorem packedTree45OK : packedTree45.checkList model (((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree41OK,packedTree44OK⟩

private def packedTree46 : ClippedChartTree 648 43 4 :=
  .split 1 true packedTree38 packedTree45

private theorem packedTree46OK : packedTree46.checkList model ((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree38OK,packedTree45OK⟩

private def packedTree47 : ClippedChartTree 648 43 4 :=
  .split 1 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 12 3009191596121291444925441332455630577424277922788203430290222837999687029396066693630633093965302890469348659135710890462383242379766329356031007402300547615643685596408020250973053058 (-470437882710471279813/125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 954097195684734253611487440975655972323973635177565023091512192407394843483070702652833529211318193552899405203709155035943265359573751858199075777962639970520085185443134065741907701745468106966822945436374073084244263267726548662680890944495747 (-470033379616604144637/125000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 624312908134117701217029865637502335320892574797794007973329334039858772681905916458123592829222003578159231006611870838000993256482951896969146365166464430024558959186907221249373655101735362503806152128025385575189215499939176810382299530211458 (-9400744586997992709/2500000000000000000:ℚ) true))

private theorem packedTree47OK : packedTree47.checkList model ((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 1 true false).bisect 0 true false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree48 : ClippedChartTree 648 43 4 :=
  .split 2 true packedTree46 packedTree47

private theorem packedTree48OK : packedTree48.checkList model (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 1 true false).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree46OK,packedTree47OK⟩

private def packedTree49 : ClippedChartTree 648 43 4 :=
  .split 0 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1276293491186184265853028444966365134373782566620462651434564086757089236482408161337009246056683962835441448125670751322634454615403054007627732910871599283943689025092810956802826301123608110337225373414205790206321118700952682172274864269086850 (-235209425505653451927/62500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 878164894814069806310753428618838507822611485218788142362816985473558258494124333583532601997405980030717718904889057934776358347220823511161576570717487145303756609927858702242794558111290459668815279171499140911053398662242138394191422344298787 (-940715645231038394757/250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2388420935161051419124482607888650489037331838825475660415591203066930667193935143725655386467116678720800860209538916680236111356272486618470842466223210254540631308253798719361456441093124614515239250242451853073514487893586686108092210440208676 (-1874815978709085006831/500000000000000000000:ℚ) true))

private theorem packedTree49OK : packedTree49.checkList model ((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 1 true false).bisect 0 true true).bisect 2 true false).bisect 2 false false).bisect 1 true false)=true := by
  decide +kernel

private def packedTree50 : ClippedChartTree 648 43 4 :=
  .split 1 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 540846740737691823732617498996981733781740046942268420553238546207941795677472066608043757594910354523826460332648295123285277327714750841917213343435971868100304694933534855211542332299122506911341041619423106225371072347467886509279569082482981 (-934923592387537039791/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1880388223480220669395210287969781783351695578430004553961582895675643823236023564188137037155489633811659388558623214966552680068185937666511076588464403694166894400666111602138444819136968939418257633210197925076531638267272750228362914471878950 (-373239685808887364403/100000000000000000000:ℚ) true)))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2705428265181014769192033075613763897225946521420997061425512379884676976422224562671885301697712053039950707197123008102740130352363164878043822300558202543660591202799938859085112325342288389752941292588911977714161312750014979429966640047882533 (-373437814040700953097/100000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 487984858162193492281655886878760645212411584658756853614977677934363276163220756042066019640709164532876339592058597950545726018503199887030111400544644889819916997014015561935105296472099183999644563823640803599324201731512816023381330316759170 (-1872691693986842008251/500000000000000000000:ℚ) true)))

private theorem packedTree50OK : packedTree50.checkList model (((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 1 true false).bisect 0 true true).bisect 2 true false).bisect 2 false false).bisect 1 true true).bisect 0 true false)=true := by
  decide +kernel

private def packedTree51 : ClippedChartTree 648 43 4 :=
  .leaf (decodeClippedLeaf 16 1924600441083568054138653911036176616994012390789042199222323882566187062216844369147188301460557609218550988191197035578808183707337450261742454567131987733154134301511255533956702923649309456072114175251764056832277822130723798669547014006395010 (-188040684046777429239/50000000000000000000:ℚ) true)

private theorem packedTree51OK : packedTree51.checkList model (((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 1 true false).bisect 0 true true).bisect 2 true false).bisect 2 false false).bisect 1 true true).bisect 0 true true)=true := by
  decide +kernel

private def packedTree52 : ClippedChartTree 648 43 4 :=
  .split 0 true packedTree50 packedTree51

private theorem packedTree52OK : packedTree52.checkList model ((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 1 true false).bisect 0 true true).bisect 2 true false).bisect 2 false false).bisect 1 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree50OK,packedTree51OK⟩

private def packedTree53 : ClippedChartTree 648 43 4 :=
  .split 1 true packedTree49 packedTree52

private theorem packedTree53OK : packedTree53.checkList model (((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 1 true false).bisect 0 true true).bisect 2 true false).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree49OK,packedTree52OK⟩

private def packedTree54 : ClippedChartTree 648 43 4 :=
  .split 0 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1422028702988608226369909637717327090044238390051320597193883913418676848321894996735564012714078995881323228468507966095390842718750799329234550108544225859401617710996298017792957843252654592527708622184874248133159728783521260047913032034267266 (-468529634462829686031/125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1029097902007717415660461209305803744545969314574060010620048614974832537653534638879532747161184387502103399229947967570339873521825991600922251013613594666222038940411533458178087582850695159326705594973196607566465170117861920639936979093364866 (-1880795875432995707283/500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1982679471920304331730809039031652512928503274231653476432029503865078107262686690098795351587439781159823979139633925056087563408828310899084654861343913527611086718912854680731840513130656123574632614796203786291477358056599510857323196123611428 (-1878026866257446773611/500000000000000000000:ℚ) true))

private theorem packedTree54OK : packedTree54.checkList model ((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 1 true false).bisect 0 true true).bisect 2 true false).bisect 2 false true).bisect 1 true false)=true := by
  decide +kernel

private def packedTree55 : ClippedChartTree 648 43 4 :=
  .split 0 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1359731684178310221424080560200682944744051332602142637810814338378504791931548518222422987302841235094463236325973417074136478271199237630628109867743869792596477443541085413490796766707206492929619175523139392442842503274623941431452519454638371 (-939126101852407068531/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1089679443870500143443822003559259973669545924540474688179485157998481528454452814989513699804550453408965561180773706251061756869082641644966218843412325904458508574107007738329243034628523692209922209761135032462206125998084444196176779102028067 (-941533825451090169093/250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1692688774487065486732004462741945733305102672353398763028776830559942990754642527625954407951994283067105598611568814561698611740780142535083338220610373598588040580957820676776751196287947726913750461016201163028791441898003626312379299614507139 (-940206616017894914169/250000000000000000000:ℚ) true))

private theorem packedTree55OK : packedTree55.checkList model ((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 1 true false).bisect 0 true true).bisect 2 true false).bisect 2 false true).bisect 1 true true)=true := by
  decide +kernel

private def packedTree56 : ClippedChartTree 648 43 4 :=
  .split 1 true packedTree54 packedTree55

private theorem packedTree56OK : packedTree56.checkList model (((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 1 true false).bisect 0 true true).bisect 2 true false).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree54OK,packedTree55OK⟩

private def packedTree57 : ClippedChartTree 648 43 4 :=
  .split 2 false packedTree53 packedTree56

private theorem packedTree57OK : packedTree57.checkList model ((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 1 true false).bisect 0 true true).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree53OK,packedTree56OK⟩

private def packedTree58 : ClippedChartTree 648 43 4 :=
  .split 0 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1611243744777880168979101039284970861426568010899921855940599471056385668513165799056749418669394243226519320596110919078737071570851700608293419663998132867921123256311401070800245216410562049302615939132633540036364992045480162630696598140518691 (-929156128093976527233/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 834097055351353650076929007027549252735073707801626345001361158653165018135429727167875388593784923850061694492837762799724862011744863901034731686133875361620354284689659348353840318666675223204608742573826982248089095343321039408104015364501795 (-1874490039752547052647/500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1311591120478330180150896480204177212829095000487639573544470980043539475640444124320313048018766786447225110483513531949618524390727486757609505049277076353290570130728406809697898420155706237446555741897252453200142546120702746961177583328747812 (-1877127602750174276619/500000000000000000000:ℚ) true))

private theorem packedTree58OK : packedTree58.checkList model (((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 1 true false).bisect 0 true true).bisect 2 true true).bisect 1 true false)=true := by
  decide +kernel

private def packedTree59 : ClippedChartTree 648 43 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 1934590090440482663133822914010864764775558966577542674167372855165037440813398823063917218959007616388037633845953845462450249512530882552677376082326329738467443337986007393926324656213806303281022585242838723347211613166916988776905373894213908 (-58176714164130183/15625000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 828148899960979110004902660015538636933460620388278185442230256320048368871898843019193623414314008210895044666988148162895011157578882157717280416864748023034446475870211448186934427495623474408845792174464742170332639948493642592059548405498132 (-939848403278681387061/250000000000000000000:ℚ) true))

private theorem packedTree59OK : packedTree59.checkList model (((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 1 true false).bisect 0 true true).bisect 2 true true).bisect 1 true true)=true := by
  decide +kernel

private def packedTree60 : ClippedChartTree 648 43 4 :=
  .split 1 true packedTree58 packedTree59

private theorem packedTree60OK : packedTree60.checkList model ((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 1 true false).bisect 0 true true).bisect 2 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree58OK,packedTree59OK⟩

private def packedTree61 : ClippedChartTree 648 43 4 :=
  .split 2 true packedTree57 packedTree60

private theorem packedTree61OK : packedTree61.checkList model (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 1 true false).bisect 0 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree57OK,packedTree60OK⟩

private def packedTree62 : ClippedChartTree 648 43 4 :=
  .split 0 true packedTree48 packedTree61

private theorem packedTree62OK : packedTree62.checkList model ((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree48OK,packedTree61OK⟩

private def packedTree63 : ClippedChartTree 648 43 4 :=
  .split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 1291012560014276383460985873349487691300042309902700894669724380067447379336941014861902009349584832549353029590820801831635092794775541392237332262405479108696795646685735152269738601302712805487550678247038850836923413818196047881273985536827674 (-375930463425361036581/100000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1218426638652456393060512345405822247853784512818362526503529339427034860536255902446115046089792765520106800977172019429286276326770010199170565043581733228740485570645236619876740970002709207249037491438276386608757587766498713723692933123764507 (-29398047865805114769/7812500000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2238850182478495838634079213325263789569075537918713933986314652912768127124804873829416487542872052246728066972459698255174829732030872466405650162873378239197652295133662678498881210831045445805293935615141855858565600923330367018986184668442909 (-1877540413850571398289/500000000000000000000:ℚ) true))

private theorem packedTree63OK : packedTree63.checkList model ((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 1 true true).bisect 0 true false).bisect 2 true false).bisect 2 false false).bisect 0 true false)=true := by
  decide +kernel

private def packedTree64 : ClippedChartTree 648 43 4 :=
  .split 0 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 763160087074308447564873371440696670057528439217513255175507340025697433539961753733015710705008374795974623869602901501795018786306153911098366053778489989356569571044640529321534985899427684557022428461045371761801514450808529042629492627120415 (-935465314474483388859/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2308023174421799445846512815194303184039257772844531533808492832190347939484216731352764477057870940809160671598471228794043705073358511085919759054632488012187722357292587114335589017339017052644313858202324536870477078832933002311536795336732959 (-465389108031750016239/125000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2081029559173516687287302135021776500389892221433954911946349145775978975513948799777603862440626932978996271193450242380586999091064833086491743392110260444676631382164371974974637476951115532844307376194293431796039311800458602244429295957688608 (-932214354641148689409/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 507851165287703354177220858139221879051394322983774595740560056383192105060185379505930482573498787900790955403664247023493572678898332119482167997500775944274949674410472979782097168068416541708048198749082330015671418528893027871728528400896289 (-936784578149989439007/250000000000000000000:ℚ) true)))

private theorem packedTree64OK : packedTree64.checkList model (((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 1 true true).bisect 0 true false).bisect 2 true false).bisect 2 false false).bisect 0 true true).bisect 1 true false)=true := by
  decide +kernel

private def packedTree65 : ClippedChartTree 648 43 4 :=
  .leaf (decodeClippedLeaf 16 2080979340689819488257652921766203257691266710874562699010763983821212653871194945391716605056505640185491484871351868593978527851366316245742742023696438078506059158578507406819916012706278908442166725255290980594154192859479431959817899202302242 (-1881302157064106962119/500000000000000000000:ℚ) true)

private theorem packedTree65OK : packedTree65.checkList model (((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 1 true true).bisect 0 true false).bisect 2 true false).bisect 2 false false).bisect 0 true true).bisect 1 true true)=true := by
  decide +kernel

private def packedTree66 : ClippedChartTree 648 43 4 :=
  .split 1 true packedTree64 packedTree65

private theorem packedTree66OK : packedTree66.checkList model ((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 1 true true).bisect 0 true false).bisect 2 true false).bisect 2 false false).bisect 0 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree64OK,packedTree65OK⟩

private def packedTree67 : ClippedChartTree 648 43 4 :=
  .split 0 true packedTree63 packedTree66

private theorem packedTree67OK : packedTree67.checkList model (((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 1 true true).bisect 0 true false).bisect 2 true false).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree63OK,packedTree66OK⟩

private def packedTree68 : ClippedChartTree 648 43 4 :=
  .split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 1229572693621780269480223487640040638451658202265232043730044223294751799200454743869253738627430377639100754149804436310709776753631862266896073511595199782592386075009461470330750768349906975488799807847621768335704941446144586754490631755702554 (-468814914007723153239/125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 837426816917978490157212632838027721135012239482628752111340172478379700858547201657542767923553002763181128058682124198581552863867438639983108205247864166250274608814382710710834954049557194888044862075698326169705963996465365645119471432941697 (-1881082493752253148147/500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2266732562970377273910616576730143408043638268019778066250975345091442102618616511599584862283285739234538772887464441487329740262085006143905034333438714440701240954079792854123165986160204600204387716531381691560458237772977336972781278559596675 (-1873742117701089814701/500000000000000000000:ℚ) true))

private theorem packedTree68OK : packedTree68.checkList model ((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 1 true true).bisect 0 true false).bisect 2 true false).bisect 2 false true).bisect 0 true false)=true := by
  decide +kernel

private def packedTree69 : ClippedChartTree 648 43 4 :=
  .split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 1036040555285052096022326450916135473035928756274819881514727158081471589456553842574381704573342464303547841890770472584608426134563090489344506319534137374427128613711172711047629183702956572665941173777235364513430576770346140780961339539357982 (-1881589435606210981173/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1063245272763260252885838588770556290141927268983667923725785739071415496710232461664145810185955013709236986582060107787053332932720269966066343482065898862968146387386239733809505626757732848009047423040493899645830060959503746869622591571366176 (-75231635196846051483/20000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1456037738491599869235180178204378528096948136206815483716142077916438716379514654598159657537880409837264937297227737821625897152042418110195236493524916753351396297362871016393878527928978157510034607973230831246903973997462534258702777630073122 (-1882098529726673550111/500000000000000000000:ℚ) true))

private theorem packedTree69OK : packedTree69.checkList model ((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 1 true true).bisect 0 true false).bisect 2 true false).bisect 2 false true).bisect 0 true true)=true := by
  decide +kernel

private def packedTree70 : ClippedChartTree 648 43 4 :=
  .split 0 true packedTree68 packedTree69

private theorem packedTree70OK : packedTree70.checkList model (((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 1 true true).bisect 0 true false).bisect 2 true false).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree68OK,packedTree69OK⟩

private def packedTree71 : ClippedChartTree 648 43 4 :=
  .split 2 false packedTree67 packedTree70

private theorem packedTree71OK : packedTree71.checkList model ((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 1 true true).bisect 0 true false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree67OK,packedTree70OK⟩

private def packedTree72 : ClippedChartTree 648 43 4 :=
  .split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 1397607021987391869859168921439081106792487269439932813397400663670554614144172778490730015677484234934232601077987547592345665051084668686499994911876453034979178409220311871896668826483852205812668849848607329901175165794340664824616750419755138 (-1859368941925208987289/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 677252905456820599873483381406816918044496716721666760326295905760917702417770047725330376398299719498827133498173399197746507596471432278704710298777032709996749292209102093218243927100616696594525281619463786747364539263254741426869377098330241 (-1878613130029334638131/500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1345944288038694192267007690224954966308838002409454889920942133966997788426000416617936583445640857884897337293801466163337319269804994800210448861210810466237281341357315103302358099584063607537953305652037653600509925145326514609529821957165186 (-468840017501176471179/125000000000000000000:ℚ) true))

private theorem packedTree72OK : packedTree72.checkList model (((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 1 true true).bisect 0 true false).bisect 2 true true).bisect 0 true false)=true := by
  decide +kernel

private def packedTree73 : ClippedChartTree 648 43 4 :=
  .split 0 false
  (.leaf (decodeClippedLeaf 16 1967881741359449209112398560950771629912485841814983162277099258284429557032265739108812799377027947330147281742815493836518646904393142301308879664230523173891058109562214909637809473546005072121055434231396193103038900312560112062120637337862430 (-930462556452252711/250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 683171601767805164389135584084886382663849850861853261876809675073496081610539232025978051127935028177859744460295932548107484400099983383919579035040440438599463783389633626152488692700467655050838262152958462384339822032764100849253947780104322 (-468782708361999932217/125000000000000000000:ℚ) true))

private theorem packedTree73OK : packedTree73.checkList model (((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 1 true true).bisect 0 true false).bisect 2 true true).bisect 0 true true)=true := by
  decide +kernel

private def packedTree74 : ClippedChartTree 648 43 4 :=
  .split 0 true packedTree72 packedTree73

private theorem packedTree74OK : packedTree74.checkList model ((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 1 true true).bisect 0 true false).bisect 2 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree72OK,packedTree73OK⟩

private def packedTree75 : ClippedChartTree 648 43 4 :=
  .split 2 true packedTree71 packedTree74

private theorem packedTree75OK : packedTree75.checkList model (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 1 true true).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree71OK,packedTree74OK⟩

private def packedTree76 : ClippedChartTree 648 43 4 :=
  .split 0 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1161713352615616930808000576850170415443200591126854255446062701646084514392084302272513176981659689700940955059390375118773660127905923147384747855303908169719378933349935432487304423751023976824066179343787883835560761105153095948227470631800962 (-1882798078280693096163/500000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2679642402195783976222212023631541336637166333185763565275735352366395962145220559779682702457668212009534971124299975672261882936134915353953276197513046517265349437079618673211160658999630337810324742454082911999920386339307060230513404432777509 (-930227306320690743/250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 183893862802688744459304544621805207902078719922060505082968719286013591085194175246783839091895115818586247340341630564421912570111109935663658694800597993131324858564668961602822516652804093969521028832871116462363102329037199600913328981692710 (-187274493713428050567/50000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 910273884813798571958188716628218220601716226667163822637723383327972532350178353577110839896882729040329285598366729598419832726005628562500147051996316645810418768405221167234078699158361671652584692089385477819185936411274873366952339765625124 (-376610823289863722499/100000000000000000000:ℚ) true))

private theorem packedTree76OK : packedTree76.checkList model (((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 1 true true).bisect 0 true true).bisect 2 true false).bisect 2 false false)=true := by
  decide +kernel

private def packedTree77 : ClippedChartTree 648 43 4 :=
  .split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 728324295922433714829311319730372099825719116122925484752437766201859359446450910768152403123222842303119600056126505891345022178649222798483543569651534796335779433010037009870131991427406705472467609292847706106047622818974175087439457697038633 (-941086463755159491/250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2158823434229797826107409677554277500882745091148444528708487606429326989382673973843514583431933686160468539848246222534167978619364075466056422292154593329151454554122457923983497218956202584531646022891745126612928637400884899639977310469128490 (-941101501113227055273/250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1040696209846565094021586651995635132407883051179095344531410937719693328721694962136952601497235258163405359479915022822994373987888117979420058642058013272558801293379928127087244882240375708328810621542549774647330416453842883467593018888847636 (-939286326214951834797/250000000000000000000:ℚ) true))

private theorem packedTree77OK : packedTree77.checkList model (((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 1 true true).bisect 0 true true).bisect 2 true false).bisect 2 false true)=true := by
  decide +kernel

private def packedTree78 : ClippedChartTree 648 43 4 :=
  .split 2 false packedTree76 packedTree77

private theorem packedTree78OK : packedTree78.checkList model ((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 1 true true).bisect 0 true true).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree76OK,packedTree77OK⟩

private def packedTree79 : ClippedChartTree 648 43 4 :=
  .leaf (decodeClippedLeaf 12 6097610454803924683878373739194154093344975536753010252340953080290021133886583851406476077522487431263455383173749599081822925586671065342865402690422064777023205331884883991152460052 (-940612960477041587253/250000000000000000000:ℚ) true)

private theorem packedTree79OK : packedTree79.checkList model ((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 1 true true).bisect 0 true true).bisect 2 true true)=true := by
  decide +kernel

private def packedTree80 : ClippedChartTree 648 43 4 :=
  .split 2 true packedTree78 packedTree79

private theorem packedTree80OK : packedTree80.checkList model (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 1 true true).bisect 0 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree78OK,packedTree79OK⟩

private def packedTree81 : ClippedChartTree 648 43 4 :=
  .split 0 true packedTree75 packedTree80

private theorem packedTree81OK : packedTree81.checkList model ((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 1 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree75OK,packedTree80OK⟩

private def packedTree82 : ClippedChartTree 648 43 4 :=
  .split 1 true packedTree62 packedTree81

private theorem packedTree82OK : packedTree82.checkList model (((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree62OK,packedTree81OK⟩

private def packedTree83 : ClippedChartTree 648 43 4 :=
  .split 0 false packedTree35 packedTree82

private theorem packedTree83OK : packedTree83.checkList model ((tailRatioRanges (1:ℚ)).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree35OK,packedTree82OK⟩

private def packedTree84 : ClippedChartTree 648 43 4 :=
  .split 1 false packedTree22 packedTree83

private theorem packedTree84OK : packedTree84.checkList model (tailRatioRanges (1:ℚ))=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree22OK,packedTree83OK⟩

private theorem tree_checked : tree.check model (tailRatioRanges (1:ℚ))=true := by
  rw [show tree=packedTree84 from rfl]
  apply ClippedChartTree.check_of_checkList
  exact packedTree84OK

private theorem numeric310Collision37S0Grouped4Support16Fast (p : ℝ) (hL : (31/10 : ℝ)≤p) (hU : p≤(497/160 : ℝ)) (X : Matrix3)
    (chart : ChartFacts model.core.parameters p X model.core.orders model.core.signs)
    (mainPos : ∀ i,0<signedPair X model.core.signs i (model.core.orders i 0))
    (bank : ∀ j,(model.bank j).eval (chartPoint p X)≤(model.bank j).bound)
    (ranges : (tailRatioRanges (1:ℚ)).Contains X model.core.orders model.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(31/10 : ℝ) by norm_num).trans_le hL
  have hCore : ChartReplayFacts model.core p (31/10:ℚ) (497/160:ℚ) (497/337:ℚ) supportGrid310SharedP497D160N64 X := by
    refine ⟨chart,pPositive,by norm_num,by norm_num,(by simpa using hL),(by simpa using hU),by norm_num,by norm_num,
      by norm_num,by decide,supportGridValid310SharedP497D160N64,support_checked,(fun j => Fin.elim0 j),mainPos,?_⟩
    simp only [model,asRow,Row.eval]
    simp
  exact tree.sound ⟨hCore,cap_checked,bank⟩ ranges tree_checked




private theorem physical310Collision37S0Grouped4Support16Fast (p K : ℝ) (hL : (31/10 : ℝ)≤p) (hU : p≤(497/160 : ℝ)) (X : Matrix3)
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
  apply numeric310Collision37S0Grouped4Support16Fast p hL hU X chart mainPos ?_ (RatioRanges.start_contains chart)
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
  (∀ (p K : ℝ) (hL : (31/10 : ℝ)≤p) (hU : p≤(497/160 : ℝ)) (X : Matrix3)
    (ordered : OrderedChart p (((⟨(112769/100000:ℚ),(1204569/500000:ℚ),(877/1250:ℚ),(2505655196147/10000000000000:ℚ),(1747469418119/10000000000000:ℚ)⟩ : ChartParameters)).k:ℝ) (((⟨(112769/100000:ℚ),(1204569/500000:ℚ),(877/1250:ℚ),(2505655196147/10000000000000:ℚ),(1747469418119/10000000000000:ℚ)⟩ : ChartParameters)).A:ℝ)
      (((⟨(112769/100000:ℚ),(1204569/500000:ℚ),(877/1250:ℚ),(2505655196147/10000000000000:ℚ),(1747469418119/10000000000000:ℚ)⟩ : ChartParameters)).d:ℝ) X (![![0,1,2],![0,1,2],![2,1,0]] : Fin 3 → Fin 3 → Fin 3) (![![true,true,true],![true,true,true],![true,true,false]] : Fin 3 → Fin 3 → Bool)) (failure : tripleDeficit p K X<0) (cut : SmallRowCutAt p K),
False) :=
  @HlawkaSchatten.MiddlePrimal.physical310Collision37S0Grouped4Support16Fast

#print axioms solution
