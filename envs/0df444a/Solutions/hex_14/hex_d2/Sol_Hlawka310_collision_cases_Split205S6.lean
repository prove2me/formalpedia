-- Prove2me | solution 1 for Hlawka310.collision_cases_Split205S6
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-12-03T17:10:57.775591+00:00
-- url     : https://prove2.me/submissions/0bf5237d-c512-4423-81db-b18b5b993c76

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

private def supportWords : Array ℕ := #[566998046086943848958110379318136256951502491211120757295593567180623082608422969342702825505498473564850094613515903613010276078824271518424327198680910435185999933924873826168593200739985108178909395629479121195022978557418282478624292454720126385467328617352036402731528579997887711777919325747449230808180304230146478714572870252833319955020771001388378952240823977430997900254391831000651765210331229310353147,
  633336317777870099713316274103691434957566830405268986551806756955428851086390764559446498647028933772190219956604596559959345712701746606855307520459222437634149635179196250030416951429734498476440005916678944581883000166805891094774859639333102541868386668984224143712492325162388909012713359860938062321886896072648276199554933337030373267922896373783131267699955339883837668154792393294693086496570357646967271,
  687090311689346971940212437682843949118808154037230701129565140694552532297748304203847089004810243319373109119910843048405344794800562316061287241130469762635841830900903107347099599705943774477366054077452333607782961110312380166603380158831929963030603006556382529180102168984013314426624396360612529991249455079097883996347335782864975120241896514901570914504617565785055944960333889781225349486059221869802082,
  419173907774562883170483150375027689869575585831915287260330420273446300042630421576927619658109811992178840481974827805243360386296165806490652287905792536848620336193968713119771401374132039990413898054477438891588838745661177560330804407879555492858489068743289137891380905917652187892905011553466604320009299665260135764170059266330841623413768116504266344140655894348588842346643154498248932141251425262632637,
  666464503530691810092947060848949881911393152841737365910142405369437394003564306959210501796981714697780266871732794501451619236879677787615035478467392138885864327669695643576647885198179508553495893905471845777553430806029562205954964405705281947002951540110624332030504589258367379514109671458344755246826492971697688215443407246077181310415198027670940824437917428040634799865478057646353531000302119001686523,
  669230742926567388325681593517289610634563145349613635097157385588348322866822526931294160023892384276150675203049229007336820097713039734291504993050689231568000747754233921172847888098438272359361746296522918503779889925359342307472698476482847727678809004320111541163730633353236977380632841670535791295921144658675472739910617330201319437523340931952234809403976545198711722013293962185462130478130719827683042,
  748074344445434543159827810529934154679487353294336153248735605401561007514984163340499247352792503689738043465184163100973434349666334737343700328835497819761025131454890236229944671875969418209793657373732594450852569425655750685734285104159954583723664831493718556896980840176187570525377907934290376339321962851786509050509649043654433415874557131804524342061870963028672809564110800467712983644462623966960634,
  691692099609146299619868938927820961845365811219667706467528658919684849881117558408185814388124821289010354735708771860516744407243121890172701056536197828163422897084153900310828480165198798060899124574696298155749938818393886952874261051164079281372562068573514962364936383629682532454958573726333307471199075896150901331341581524265382653682945240259571575499966162809851517540950996650406599924199903680387712,
  365631215841053814842990793297150430790540415773010301440203321724000609125348019556331608573480106797903908802625809442523916208533726145575536444240813671078444955863078257360073152957870353140013779762528827260480366805344286426334053029080639361971449950144694930787486924428928227882306042918476971872803336126215500836111669131395216448874438187195243951400510752761105694800200020815969813539039613736542410,
  729361112644379641273361084637639772931749898216969644135532847975034387723213585297112354071800342264995050226931326688930445501449736698777824310452188108167177823795728764313205326895915838682327966379362526364939946095599319992424678355543996139386037481351619692432853191009479109805323446860117933832438094333588439088766828177613792076353974360004714718935491157905530945748951246664434531184700311648867873,
  812247076300593886117788977258453125300895044413735145211253670226732212592655475469284219484418934462149109664742625042435747283940861950719985290101806550940784536029146646427331190608915115254041576703969270666723645698000752540483852740049853748077694037700185857963388293319175589717470579857892957461656093494021362539951682312114143857652777280296676450477026722470221291913274660892222751313214854627963819,
  746877071911784356312564650032980949063039590775559930230785746351083697616182347230608729772535386029407797635901465961705996461780529324059929378236362671562274682214060694605537446518119526808345197448738080289772633860205943017081120997640867334755815516012023564903986393372782562125030996319080908765238857241134786302455796345027106714978158308536942786541314904163065198591957986100916339604851077380369960,
  844048603186409384858169802649743433625746109942680093898605560634767513541361679298144447288373653329222238338809618523331385789965647434978040674379049805790414188145063039273772541362432779646926002815794078192316566535119779387524345835402265152764388634759104582103556670499564202563246685616275708253978370220357988600392305512451209926727811974410561484753326260497241398791257757998507910567932710619375619,
  808853866127209852879474613951430713870478689252842325985322538670750571749130218639621464240528842683964724966215940946122105017796930490532440682943049859802062258262412504253020987317249596102665049341807020230381904388763178900293433798083426103683784048649853791033219779238628131094157538085856084624186022735218020955369166900351967871701410412993911538724429369255342829967913955198429810574681330841499165,
  643761521526308470102542677982976188570641873756241747926887144606701130295964480638230040079280178160129311297906847426278914579759202927165264914428442166106940162152578702726484467767984130209792824762898374202003243291653107643014632972172134843984568222409120719436167612293926338177777535175064273425398305476661854463976366117389870447648390931455160011726882744275173365265442030995884035435142536403302195,
  739751124085469285448250222566089628780469343255663579006734320665518822427233631319339524202837669923390237176777621692721128190497453125516778563137476686376140890975950805617297007922749004880989488801472139292911095066289773347860310963241794927772217279467032485553969719229337072267110133593549110678206508038531088824974000675023280745520001211552760237976355060910887235667287329614867010578018878563646245,
  847031011189725829396198211134909024381658138312274345077542546470428431577057036945225180624647902591788245222416763200919114955395360667829186583152452639695829903399867817788459701427584321049680577692371098905039507999290681449317631290622515763976002369972495954021556427256283683310371667424153624284664317004378814013277711585374812962740888899380416937864102005451938493062024233673618646112387926041967819,
  339617404507054896791917169426719080214341399545266020937380175123991084228814215675589993916447449087437723239241637630952881718392065931932402638095226281051836792742521189323061569838659311395502571263195946662894533313485436120904150905220321728075227925370990720602804339743124280480167188892176898649485032905872482799449383119981407533656248907023965770982135660501685027070610645108828122123350048287492318,
  899779394620970891526096019404111673334717681741972112286119384960909692817803401157285491782437261479592940014465865613855649433074493291399141102860071353704320217279404516978082922491634771797331419980905305464126992029963430225908732590423431750791089044141561283688961661805263327773676874556717845212419995755128568191737726762310499998063842190220038477885789672044823994662285981835375079498793989943268594,
  334330853531406267551158909083869311484678796254567922141473164717381098102130040311188362281859789602883279821014756830404675146838355757880652713175077800936438295970175980809342639574012752029529725570163000793503740829836445142359581786685766762180996106314664652180339380560901950016270314037949658755417095985224803099742002907292049833327674863028433478731329188054627049865335875879718709309242317846826599,
  921489871651990833910548132036955071814491291068697956582300533653920873389468899219251302696637185769651154591690181370267254133565151488593828160325201707675533211634139812969784058574302809691956487727875967436409295140965944340955156402496195600891787683637980195808403164247481633730310780951112611177572289637498296278266739517856899540373580430051145869601043789390712401932799680152877607624702093406010910,
  834565041797303996667208397177832105239099070302596870435240942392344491088466737624192384515188971100327846866150781194779073986052755688814256653522313572163664250671144099068054394263564997387859465802142601064767319507725256173026338250318690636458438071291834308617760296052620983197745651344124563153808481832756890282774307309436084794371389583802987157608644907056358804986874011508242486512259169576661152,
  1019607801400842475811373938042928999634569385727825456701965274354921680965248434027771345118761433353036912749105828979722356504498364199439058950622107602433818257375602736836142623377598616423419584445908905001352143594632496357034281007469942564876980874798826243021754857282997851822768280257011408501458753196026391932828034403394946381806469523048682684219608615951362825129770154933777439406537408925158963,
  910302031641479720225214728583086474164450499515079153512887848078047717823827223744003017175685372990725280803561058368082861632144598667875245306185761137849987811289142024920450134503977402100995486574943065721179248150801489126416509503722712228109117894782884777683896440907190628400287127014167159121619560588466068029496951521473808411785638573458246000235421883936043299585805210709285112325734800710682873,
  755598710260254839988859318343354214835426988531065544390520779872963864234662935557002920815419701076872940990301730768192481853830310085214488230961146963730302363411077492634055765065303064026050464749154780817484990520743160359947710144328250672734324320350881762278167695995539620226404116053142415059324752302730049551421655737313683061914087564342305994961181521972963737169879632876541465108833717177658544,
  762888180478329267287801064899217494192154646747796571385450959368554953131403760634692186441131256521811287430165386321180156332993836019082317745896089570030412012768674077070019990095038118879922443824935574701157213746846876456218964046762574588822087818804011595534482680597739382682742341524049666899224612614668133644329030462204481532610912459164569811998804176814304359696889512075324958633312245538224521,
  968925667118074708713257573998445166887408222073850204784060070351235985014084383882022578035706434945043872492892249845816007335816644737668727235635746093880634738018092077755561166657737158608394190951780371833879437790751709888273742666910102687679739361406395291668971547582834376979977105820926658466164249093189973549326460436821004787745841881573939907137203538404945024926742681350415229416612336694952994,
  737847319826687988236093219029697976394638152062591422628329857506648867589500315730642277569683861519334402478929895991375144759357982079852112015182328416127744388063492677484122908298818691958500096110054746681749968023398213105601662167786024039982175115833587696014268307767077545192306796613929106150131052114562788359798477894576116313144351850816850471726650216281343714249022900233261681183784099761776011,
  907496877504102908162942099918993981636982838844361793695145048072745129211394601545849272523763338459071466681304369588674441887743395205695289621973803347948603785864831889639680718678171011766508111174328051218922776915500274827986744089168846250299962875635075721627340679253047748487945044276302700358822168762403396233850370375661506951205750326744342420573344202266164435968867669622289599721443350722349506,
  13215698395495376081119836672282760425042949518177175257549237777041621687897599521518627412983633599668147403692071250328118264643867157678702469072121735412479946468336339746757339127354262072775984202920117955274169718983014428716]

private def model : ClippedChartReplay 64 473 38 4 where
  core := ⟨⟨(74512619/65100000:ℚ),(256391473/108500000:ℚ),(877/1250:ℚ),(246134953621/1000000000000:ℚ),(42795567639/250000000000:ℚ)⟩,![![0,1,2],![0,2,1],![1,2,0]],![![true,true,true],![true,true,true],![true,true,false]],
    (fun j => decodeChartSupport supportGrid310SharedP127D40N64 (by decide) (127/87:ℚ) supportWords[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(4011702347/250000000000:ℚ),(19887659933/1250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(344697336871/5000000000000:ℚ),(40203697613/625000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(4746728884449/5000000000000:ℚ),(546659254573/2500000000000:ℚ),(19887659933/1250000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(973553671007/1000000000000:ℚ),(304580313401/2500000000000:ℚ),(40203697613/625000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(344697336871/5000000000000:ℚ),(37314200201/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(37764899217/312500000000:ℚ),(-277783563/3125000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(4746728884449/5000000000000:ℚ),(37764899217/312500000000:ℚ),(284315380703/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(4114022568767/5000000000000:ℚ),(1058326099669/2500000000000:ℚ),(40203697613/625000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(666645432361/625000000000:ℚ),(0:ℚ),(0:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(2461349536209/10000000000000:ℚ),(43736028563/1000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(344697336871/5000000000000:ℚ),(40203697613/625000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3579740796891/5000000000000:ℚ),(2013702761249/5000000000000:ℚ),(298628512549/1000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(273719829389/312500000000:ℚ),(198207849553/625000000000:ℚ),(40203697613/625000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8895152651119/10000000000000:ℚ),(149491738931/500000000000:ℚ),(276256877347/5000000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(3583033165853/5000000000000:ℚ),(661910400563/1250000000000:ℚ),(276256877347/5000000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(3698186634917/5000000000000:ℚ),(633122033297/1250000000000:ℚ),(43736028563/1000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(527121500857/625000000000:ℚ),(2013702761249/5000000000000:ℚ),(43736028563/1000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(2461349536209/10000000000000:ℚ),(42795567639/250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3579740796891/5000000000000:ℚ),(2013702761249/5000000000000:ℚ),(298628512549/1000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(4114022568767/5000000000000:ℚ),(1058326099669/2500000000000:ℚ),(42795567639/250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(4114022568767/5000000000000:ℚ),(1058326099669/2500000000000:ℚ),(37314200201/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(273719829389/312500000000:ℚ),(198207849553/625000000000:ℚ),(37314200201/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(3583033165853/5000000000000:ℚ),(661910400563/1250000000000:ℚ),(31861738671/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(3996654377497/5000000000000:ℚ),(65762106293/156250000000:ℚ),(284315380703/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(3596657838717/5000000000000:ℚ),(658504232347/1250000000000:ℚ),(25049402239/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(4387695962519/5000000000000:ℚ),(393689468341/1250000000000:ℚ),(31861738671/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(4126287366729/5000000000000:ℚ),(65762106293/156250000000:ℚ),(25049402239/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(4261469141503/5000000000000:ℚ),(393689468341/1250000000000:ℚ),(284315380703/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(6973969940997/10000000000000:ℚ),(658504232347/1250000000000:ℚ),(61098784669/625000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(4341309625557/5000000000000:ℚ),(149491738931/500000000000:ℚ),(61098784669/625000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(7227791931497/10000000000000:ℚ),(633122033297/1250000000000:ℚ),(6050960643/78125000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(66122901403/80000000000:ℚ),(2013702761249/5000000000000:ℚ),(6050960643/78125000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(1518146796743/2000000000000:ℚ),(2013702761249/5000000000000:ℚ),(265472543203/1250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(3/4:ℚ),(1:ℚ)⟩,⟨(2877560714479/5000000000000:ℚ),(71394701679/156250000000:ℚ),(962197476339/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(3930830838097/5000000000000:ℚ),(149491738931/500000000000:ℚ),(81859240767/312500000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(6305305560377/10000000000000:ℚ),(633122033297/1250000000000:ℚ),(81859240767/312500000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(7048878598757/10000000000000:ℚ),(71394701679/156250000000:ℚ),(265472543203/1250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(3930830838097/5000000000000:ℚ),(71394701679/156250000000:ℚ),(260017393927/2500000000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩],![⟨(126914436931/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩],![⟨(126914436931/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(126914436931/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(126914436931/10000000000000:ℚ)⟩],![⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩],![⟨(140820384783/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(140820384783/1250000000000:ℚ)⟩],![⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(140820384783/1250000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(140820384783/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(140820384783/1250000000000:ℚ)⟩],![⟨(140820384783/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(140820384783/1250000000000:ℚ)⟩],![⟨(1010143301691/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(140820384783/1250000000000:ℚ)⟩],![⟨(1010143301691/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(140820384783/1250000000000:ℚ)⟩],![⟨(140820384783/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(140820384783/1250000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(140820384783/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(140820384783/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩],![⟨(140820384783/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(126914436931/10000000000000:ℚ)⟩],![⟨(1010143301691/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩],![⟨(140820384783/1250000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(140820384783/1250000000000:ℚ)⟩],![⟨(1010143301691/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩],![⟨(140820384783/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(126914436931/10000000000000:ℚ)⟩],![⟨(140820384783/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩],![⟨(140820384783/1250000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(140820384783/1250000000000:ℚ)⟩],![⟨(1010143301691/2500000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(140820384783/1250000000000:ℚ)⟩],![⟨(140820384783/1250000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(140820384783/1250000000000:ℚ)⟩],![⟨(1010143301691/2500000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(140820384783/1250000000000:ℚ)⟩],![⟨(140820384783/1250000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(140820384783/1250000000000:ℚ)⟩],![⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(1010143301691/2500000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(1010143301691/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1010143301691/2500000000000:ℚ)⟩],![⟨(1010143301691/2500000000000:ℚ),(1010143301691/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1010143301691/2500000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(1010143301691/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(1010143301691/2500000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(1010143301691/2500000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(1010143301691/2500000000000:ℚ)⟩],![⟨(1010143301691/2500000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(1010143301691/2500000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(1010143301691/2500000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(1010143301691/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1010143301691/2500000000000:ℚ)⟩],![⟨(1010143301691/2500000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(1010143301691/2500000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(1010143301691/2500000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(1010143301691/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1010143301691/2500000000000:ℚ)⟩],![⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(1010143301691/2500000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(1010143301691/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1010143301691/2500000000000:ℚ)⟩]]
  bank := ![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)]

private def tree : ClippedChartTree 473 38 4 :=
  .split 1 false
  (.split 0 true
  (.split 0 false
  (.split 2 true
  (.split 1 true
  (.split 2 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 1174109972854281866368475488036241001540277677411681257859168046743021739303877507354174032910604255218422169266596468084715143153160190254556751746650641087205012318661542492786682478986200051403308889369974681923084334039161551455466273617821952 (-417327636452599170192899/108500000000000000000000:ℚ) true))
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 379210502455085004816718311974948885542345301143554964435804806354011087160722565148040365651824965822138075763983072792598515534562651768061897047648044557220538472915259004964532042682253938173388671212743207464429462531896973024018591377965314 (-13072439901937726849757/3390625000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 647249288920410863891874394347562423930532057950770201690245991211554546793601808386415027256298384901167720078607324006715325662854627423727870004916059722880682921249604820304027231878523690361151946128897292912913357108420576995279667411996931 (-20754522106207102663129/5425000000000000000000:ℚ) true))))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 366497255718583575135741579676231456326249705308029495779644490447705165508505806429040798237080531112703891811194199218677498772429639528818868570199809376485409627002961932764004554753324380384814806971445509947988409231974646343926308433002752 (-521781270028378090043/135625000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 568155385472100069421604212646509278915894166082593584222513035476683815119340608793721948094719096074456733610716640668141291686600599709169624556460514460278679129359260299604892078953684933132776332228092446011189429356773081595960968355729667 (-207115386560697105654913/54250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 395670261660266343376627916966170922915854572144543255644987184960300185654313943023319691900353328794024400675769335100426076330226921175571962414336065572896995756598331147610089467739764439932967630807216114793987088280793749519422909672644866 (-209172713907903302996897/54250000000000000000000:ℚ) true)))))
  (.leaf (decodeClippedLeaf 16 576334252159585920852609821640390969655101162280637447314559599908869781963954368437769118850623017930461079461659271942250160264059415763445405970725974495238020869481319780918314877312450673472993971195054363517495693378576913489052719484297473 (-7457509089020923707879/1937500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 20151104991782189746156369709818838319968496378485110433729062772291663942863681380425191347600361623284680848774225744146554246970364611938199021506454549725805371876818347562064950833311610111084693165275543935376833758441000798619644797055106 (-83361696141074302779241/21700000000000000000000:ℚ) true)))
  (.split 2 true
  (.split 2 false
  (.split 1 true
  (.split 0 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 698606909114941443430098112688765734196841570772315021277020866978819736641140183556585635099990856514795647727960219818226871467996126379920768638805496146273930127624077837503028226516205922916775971687784757009633881450212652379359893220208908 (-207225166684229695967281/54250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 542074254472763074194187896026111900112396147419266130214188584742055083560801320013796019515427915796880758998645602357606098941763046418562739264300726618109968901868043132217744563727589451123374099337478993252747555534223708344666119735234828 (-83799173080013992676987/21700000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 614715916267732688352518698860131955608751783541854639204170207942087576410149234012265288623944638975932377535264715447008084772533794442055352723678346264784365310577396039775567779409408928452025818569054053728168596949583894961458093943161102 (-418696318978318083608331/108500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 719256603748589582735003372949827763281034628513181277469981955040574842893201009788972840202000800147393913765322909915037779878823730356670552832440849881415722494048901960017506937288484242813300821631190537835323961940756522139986355025707280 (-52123065036355029483/13562500000000000000:ℚ) true)))
  (.split 1 true
  (.split 0 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1064860338790311478151723681890176710941155887861042606712392940984952323639194909882266232883292985699203557410230463768263166167942882162014744471871233403291710156978397256962760419480257832844154256063619813608294135902378300295766243727491202 (-20649647500129412119009/5425000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 723020932318333257033387608963491709011882146070216492541230189373190175864491131063446668748687489480686755146979368256610503982726562081513998828823864237337239214289419370089851419579019739453887044415799510644748808658069747753345527884206348 (-2618522106930446404197/678125000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1004575132865821225631365333762893751953538823813702227403613325621495986914721305487726212155415796841168552544267091437635019145107124408901073065247385094908317045615587861182456970308607871072074908741029860980470807279307788806069085406888206 (-417597983440057539616873/108500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 955653864491635561664137095799991602850382339010381444379805869572890701489734655218999202070534670848597217778185801346626606589417947868590515578341190267501591957030420487451607529950855536947849258333230999490558971836146335182423337395433735 (-209198636638266691628999/54250000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 1298013688652554852241093628361674894614481638014888577515428891855366283158777129431014542975481674870695900568608086819132461343479366634878417889459690793022922656794186392185279524546998929925234250485420375511273127650478739102632994811211906 (-209663214753286614074723/54250000000000000000000:ℚ) true))))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 1054025258134715022720199318340228619837277863643606777318468011348166110215753853678692564952398568586271844619002541763292451830673125368098980292106765949146124879567324412832016100050888113940192893663225623118292928349679055792786126460465282 (-415782249535313242334957/108500000000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2739755281622274975808992511060635022706375608692361719267714910536644427912857923705789423499069374542238976659651631384164037986543026618849055317614505255536215469747280986305494674293492231543587089027684883030767391013942732974459049960333586 (-845698278928495113819/218750000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2775557596256808991029286628524955057173962845692952577748157844812733358037744139074218114038429517916366030021836421346202037792281063195424191680325863556132816512263937628059511683356931514036649095403021714612856367586874889845026391235145858 (-51686650842582790060567/13562500000000000000000:ℚ) true)))))
  (.split 0 true
  (.split 0 false
  (.split 1 true
  (.split 2 false
  (.split 2 true
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3248375768356591448292946983368241449532845744808384190054505214818208346662551596760374858428211719292438881399878531697290337967283176074628730440510143588787721322421983584901942776051664412191997470031464401451888663671734391140318023657160833 (-10309776120559497152621/2712500000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1770086710139463072127471809669016235877690037552773833276524705302033265870989647031078112215163078796739521148409475287404331591230490383725830210291145480777983270855302116130114201361231101283380711713419949786683910007632342097837227610657027 (-29814710179294791076931/7750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3315770744670140213592301869070431585213401247383521555776176898609708270075322832397959151283180103677049299876972044520038836178146747878747235370852177138976181252057428484452963827776787722456219685832710664995571075362812014577409580139380994 (-103590265952864169083061/27125000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 2952682277626563410658664373867018282854074940290106892653156408059584895911304719083782742618719108248530949093461376011427958313992779095411242323677826211014005047062409670942765393609306669782111087421824660835724639489547312609354170939818241 (-26221703272234029280667/6781250000000000000000:ℚ) true)))
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2890381664339735928866294117073284727544667587817831242410003368656841555227828055511877311241755109726803227090843704952178712404340923892339301078401866225233622578934920921087805820288616015006581303224198075216761689376836780303231084841742465 (-102619607707294733592283/27125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3088209540740189848432234117209127809825231409134437563171071557188105191964838450611895095351879852145843750744418151342773507316704021480208774637910828708593448344506596371609126715051352972319662177769202823021843636080963788191195051990589699 (-209375439215467945943307/54250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2519980338983143626825053333750892295571097030891635426947447508496149771068710175370522007800021919564803374755428032673738619472806394009687699750279146041329168701278144652034077429952634444891172592418085835861588705826093691860435799730635009 (-10395293897786816967471/2712500000000000000000:ℚ) true))))
  (.split 2 true
  (.split 1 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 1858250702079304571675818215931905249589278684600131289220065999510086332451278686285652163894658335214771127406195270862859928025263626037284072105468542090273769031190071961208031933992916491288904334972782507192631890687803293607326377214419200 (-3685809942200934102571/968750000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1648012817317456684292051390804964181279588869089642691347714601043545656776433732524985805328469932306702528214638566506662899006862499482008189844304366652720393408167767399945944256203081537639355134053528849024953256820329209523482286529339651 (-13107395414311588698657/3390625000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3270418973818986065413165125546477895338361165216468646279823508706578280810083645261673352710807054842147145620195342357371182522225760588685311546931683540848601863850881752325475810539859627878680384167835327172141661924671536531132292229153025 (-52135870158028592499787/13562500000000000000000:ℚ) true)))
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2413961357911903700440200833286077465157404310712205422424165390289334552582952903746508801377317696843758021945705381621388425973095429311655223594940810168332275909598060843029381181596494321973023776790697201476775646486899991657339798396485761 (-1340316094165490977027/350000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1405289173693490914180162684389308273550291338881880918073583273116562498156413150126294901068134555493247325592227519704719845303526257901777661448477658668255177004510349397306725452203454436772881957653320541104605151830766246835474782020849923 (-209059618753103367086881/54250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2298873981399672645542071102921159771630617588263174755902679945016726157548445168305700503889754553659044684004071678730374307340520508686206494665892172051299900543186937520722460780981541513266050551954655165234215496251106465669883245882491138 (-104877582862829435036221/27125000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 2156787658167122544782733935405648641218160625448506176165098453787791622134367689610719487470742580180854546961153192756801499874466818823298641714808167528665438597205920691307688475043040892939466326720575117648257225301900439533351638075797761 (-419345602096761182267339/108500000000000000000000:ℚ) true)))))
  (.leaf (decodeClippedLeaf 16 2296486050824760128856548457109139248265256928024199695735472736978761786703333374801127093812549187838825495239910611343887218917990243160857808758301998610027096663936383233995226934182283423985717295249827176106778851747053824556200931000402177 (-104899501820736896664341/27125000000000000000000:ℚ) true)))
  (.split 2 true
  (.split 1 true
  (.split 2 false
  (.split 0 true
  (.split 1 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2139095800966946898603153203255840328273449375798746720559229633547996734620050924176411641893282673224721829554306996852561935777854835138109143977017059366897157847420993575031252337386168674432915044042738584612045477700401813041572197330727043 (-41692650407757489246481/10850000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1270163111463887177667531472129578831664634600061119874359435127506095001011207425120300459532888869291290586272516697015272630272702767406791638075019736782423967394800843752150094648352550170477519374460175178751954381246288635554420923524329601 (-208985193597302374804653/54250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3288495674430278156196591950735828946138007682406303274686496743550592036735916417657148524822495974421845081791550330392604382944535646311454497614541555646086508649155256242450824573714168693355408617674766468134140212975143227008996342276628611 (-104471691326628456259493/27125000000000000000000:ℚ) true)))
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 1684061197312723051192666808997421273790933249194464446148937776368201564441370068459125010261275126062886630110152197105904211245402163129590571480417494316786305625646901494064655758686639381943047080334955246363089885514758347897690623619776795 (-83916715890673024757787/21700000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1324393604001734158824934025015082422950912760820462484434598655244165476575752331607659045859096711457359091429366625903709891678021280284264310376939066050621032812514911523628569755265496026349909452847523697079605913879586970439935362775638300 (-415760424158015490320107/108500000000000000000000:ℚ) true)))
  (.split 0 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1071138144144211090935650244936474597730169248384007207722059694508046847078354014127752681054722308256341291319135670388737021715264682954348597708276594853421779993981309719369449998757657509616237939658713834086847773824630426517838645607624987 (-208101413462226961174507/54250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3129483794718706027364627864814824047644562278519346387055165849354951419575776603279492015067378682991315983927875561396833064673913114192616079054721157736409727267208626608490424793316538343500136688751211630852083537968752154660348311031808131 (-59718687347901650481681/15500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1197143300319165162164936068861964523766806550537318734575219763028278157236450399606039019292156807088089738473759899545945885736007490606411129595623516131874024160837311614488076845184528881181438133903760577853096400533677950784242417455165724 (-16768504613808658970961/4340000000000000000000:ℚ) true)))))
  (.split 0 false
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 2252441861975734833833985275361632356782439195840616803968621893864514530871928931949075772267551976936137793731250383914845524884758516936308979851902798124861006228691295472313321719288739300788717791173257712527674643557300089285805681552224524 (-20978038714284644454181/5425000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1381959718665766196045456880957046238982039657373600828224746380221056784347439959970534850256899590427372059658128281829252705476899864929596766775980364282273824986439043857795114506527247671153016019692314951145642257893452006766717199028760844 (-209019852584175211327761/54250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3192234420838959383030211524863835131497326258969354935067355741310495364613629984860289234373157088475660619953344384056513327861268842544935646045475290338424896656013780720712932063521848248281348954524518613875026313274338232626193902919004428 (-417243203696894638840953/108500000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 1291186944219854975156884589792848083259308649088790699955007417799460674232026110187150919548686188871843389880227646791853543279085340983530447004556277564876934118556278123086089983824364548992430898038838121512726916292577916842676443032699150 (-104788115829121468278729/27125000000000000000000:ℚ) true))))
  (.split 2 false
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2483666801226444445187092629012056551652541324284184067804542285202889210361200101993154472226935080317609879346191190958878630244147092208377615681025925935193913400000983387076746295014934169251920870498212869444583942362876679268966019436843139 (-104232253561930100007567/27125000000000000000000:ℚ) true))
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2684903752099571275972703849639928923475044648636632041449828809685623141278876515197115730517575005200975852250609880651716356552224375547085013187356148832938540352094928978437904520972734581017514104349033360648755712151214823429833536188784771 (-20919975128282233661607/5425000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1406415390912432184122676781962114449899114410416560342508167464820866824858205378664272046932014635368941832744674627675038799125036421777762204126112446348958659529922017181498609273767385182894679359711612823000802183870173651886858876252754206 (-26118481186385291818711/6781250000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2347608076524972987926608067401423314914951914912766149754659085698509845192541841575266603043183229958732131844342548320844645149177759738517041031621463597755330798715498273549893049558146015316501869071506927784982549823802942371476192618840343 (-103319743677058924449521/27125000000000000000000:ℚ) true))))
  (.split 0 true
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2474226924450134044518483672297873441502699004615967274964480353578994035874537291387253705600141254419889276239295700923950301699414262540267263461191939968074208575245140438173969307080099902713538598891854852624075272274540404998022109137760387 (-10356206762213703700593/2712500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1394522388091969016262417965853637671936894045033946157706670358945269275241644369524703599015001484091769764402316486286163938670860855716374494327098840022559890433701660947886800947974238063170044668466420304833195368051600554601901925991010433 (-10443198311535905060263/2712500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2253417241415063509025519212058870904277359618046481513899035416752671788895129096976996860472201872053211419460696226410803638179494362597129315300926715971049770295853161922633554202756652250722803901578653729028525472935629764216033074164732033 (-103620538989544731818017/27125000000000000000000:ℚ) true)))
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 1710011676904265592185469139742209143908532779161991380551116323997012948231805841585665454741373068708646782931112301677973907660584916551981175855057383656351034560616220832978618871756962513028514866636407387005958540190645918447728742343483523 (-26132900615885710653627/6781250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1523069672675595641051352321977121884112327619243206680214870274678720985243779549330443425848012038846332923481471094953325670077604804115860931157680070914940667896396186876342742264605261551484901166357966232674523712160633874407808313654817054 (-104459228257951035899211/27125000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2437101998734065525713777891909319421282212621809027207546211458247621091987796217993487687333661441732196842069852153125015460750072460012017849217322071804219663072026935307070386053813313552586375263672904325739020547116640543282747099901579395 (-103892466768684381024059/27125000000000000000000:ℚ) true))))))
  (.split 1 true
  (.split 2 false
  (.split 0 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1970455047944982197850574168693300229888891263188249612510467276790692067428883102874422017330532168280100139553141312486773846569692004151754923507695471527682316560688564089618947856403579481312310441926511704772295860500114648591935544590344460 (-5210276627276235106127/1356250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2951998024739252282559839429062533475914790859891914172432537963407432794505915205449333074311606765375163119460751039874048659236836759662534320841783922200245277881818033755315942032563920909676856623811994390536748778939349146052321069655138573 (-41566362600241233383067/10850000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1769391283118590785965895563698368945243764011920892407991903546119448887844226428939169019364338371431013120077114461873033858346287246699927235630818845997129550153053581406275406393452737279812795630847549416620100697442803773057638553934909711 (-208668427055426634390441/54250000000000000000000:ℚ) true)))
  (.split 0 false
  (.split 1 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1200060869196726378550204333747501656321371399664950066451721381351691734737039942279581112236624624465830383532513079989083496181163267086583052968104573231845695677865105098956137337099596411232994210459409577990355221808451355792142088838209804 (-104148776905613950738243/27125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2072224394021036135480745984148529310649376856376443419664948694922194326873612406803853171301116812690181462250730266848678277163466807963505112990301891169922301876529613260914780414602760735864864501611145119985748692029429343946170112968278284 (-208764450637299431655523/54250000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1378312132442461430444360891054397369476062840722772261608875780552109664824185015951744842665794623376690272821452991887790230664015046424838597026381596607586365829516439293902196758903911194697072436334807840260688446161603234578982890610098444 (-2078059460276293736359/542500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2099636783683124715828814451738894158297609021381488450813472662901880212316808451585992257328607228751262637332024023910080592053324251234942030395530740409894850211516160532355297518026749122314929974784547876433933479800641159282566730259443980 (-13090303804509639350579/3390625000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 984645245180816163891086526377679655278572112348347612882711308116393924347694607085095385828608863569121166543710942499602651286613997031005016740690393882463446122321387820423418785972303081435368034239319406854859252278720528575192046837743886 (-209119232888247866395453/54250000000000000000000:ℚ) true))))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 1008991311940241104725637932578521782869944665672807214012847953992811690883413546957215294836234342352270636176456240215837873002872685638323334627767958185459109444056623263888401169020100869285427846328214713991107208328059727004585517339984144 (-168668434985534664767/43750000000000000000:ℚ) true))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2173411539086918998253028179264798397556127221402919414385594723176229080598455582449787169215904223058024245143081753568968499805002569032769444416264923280421962819546834618356126282572546063401342944755912146782205733957329115970366788450795802 (-26199674386226347513489/6781250000000000000000:ℚ) true))
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 1939073079893888249910512906678254258274048963631493036395251591373672774324017278302142455849597161051418602839229880194469325087778619209501272029104151026942370302676102327431581940836897728362955677512757246052820046438170962658105901927260443 (-206977544112826923039099/54250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 834217314033527581623900628181460516605874041960517892358161746685374313358394343840554523837135508653096206881301211761322100853950856167643598547123055537886434220261188769712157707499250953797481132983634424806789360211108702307061084151505025 (-416394554537667069262663/108500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1574608058573892779112927001071718605354560158014565881392394439949801449867257026999159904407496084415915887182123154932813580579236142929988172871719681527792471747329037909300456225715020364090837255176967393339731887315205344200661908238713119 (-2574631999728990767903/678125000000000000000:ℚ) true))))))))
  (.split 1 true
  (.split 2 false
  (.split 0 false
  (.split 2 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 938181478735254627794033129544524078723526021281246849079912650905217540306828163497814859528109277925645462082006257889749425760673674772078314386759862381351208341781588313427672188107773860892559738778383399434366205764606571070902916776632450 (-207882591367778957710277/54250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3180647026664360260438792607260959736041982707501066414525557704779789527161965816695926587054133089913822016244601685899070892045575238620032444689357999616253030858479415531493092080762964403847909033817919969169345408538426492279803494039920770 (-25975520229444997552883/6781250000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1103834101742552950338053475098628001022958900768450577541431953687182620978655997827831050900560917149748231578943431676802376988075677107024794309772262153968000097447022142532797265441171429595871076386077449497176084738108464304022718968598658 (-2607004967982183381891/678125000000000000000:ℚ) true)))
  (.split 0 true
  (.split 2 true
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 988133033480114711590626031084122394453133529945748464733969718995419593607744074922109287604535624639535442805778276071522189688555664769046698612478992944063363261736400277800801305235787688055377720956266506770557084371024953684073630460883234 (-418419223019696172921709/108500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 933041689860209750281493498846853073699602455343091168800013837199269466144836242251698083166294067624978733209305291133345379815075493901410012623678280560531898679701671027094446393453075168455316552950356404979716284400821637181172352840462627 (-41392865939640012317377/10850000000000000000000:ℚ) true)))
  (.split 0 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 486232837369954063813773318226749769816808873053887047590872319316780105238061160327872206749860357059621659050851621074529501605586627102234349355919074536887671503729933105212197277680162406975730140909941777712573727392768165610355394376823074 (-207975194917812817706087/54250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1673561679274075322987788856370747838425871724976815145233117543424700898403001074657637020918836556488016466575233120570940614989359561146391416807300442729275745365656147146239365089473267205845376007847723072157226714999242538562886961181327650 (-416692124601161066686417/108500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 610264547789020470442743311926183417457311734066987083290601794672937031805384270064085211506930792635658898415704122614035122877331412345396254238396232502238727177286322651451505278589887748205488795201841647687457892811297447937102989255401763 (-104817061542940069987959/27125000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 976337185713693188533792669557085663224473370063096314960609846117055290316999930928457804774377749977216462729645265913967122935660856106591143652490467884109480106578736187516114047980234006990516934189071783137961177920979361705737764615954562 (-5985571133425335847417/1550000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 943734971021381871564833207262972084643980542647960924672867710920643697608878822371764131868899987846959653166477096486931314727057041575950065414303862887236086576902582447503826438535152744452997705875406928709851646194673152147793504844214561 (-20942629855708071641149/5425000000000000000000:ℚ) true))))
  (.split 0 false
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 1335597222689404192170916111043577453585299322046428929560609076620158222272978858916365504193368841225328825574844158493909353962150830451320719324896750172892086810097956686653051654589319501237592722007970409965229170920209858349820948043907202 (-209703395257072781194203/54250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 755978869952478944387333946962403098889457124784734615826134926254094429663690864693459287855695080476691246164173167918583664452820773468366523701157679088603851782133898983182012570390115233493715698529503715070249352246472920470024605020577922 (-208927309027937437373061/54250000000000000000000:ℚ) true)))
  (.split 2 true
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 1265365449032498550231806143142608873040164460396413875197344686238680493064675754349102062456022737809430250363350603467969609825349279052738090430333148782101998964367926662129386854986944260827156108913132452511234047711575697188385222659096850 (-29886280362301990262509/7750000000000000000000:ℚ) true))
  (.split 0 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 816762640190484104259623992289458889789529984365877683673590400795125433185181095479011970504721200180490259481720635320196254516926864693668522462292935872029173669096801957447142345923301686228894700734095403113060092355660922434331105179103522 (-2707232286148538221921/700000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1525194164586546745940668997904362815961453568959632434766759205802868200840622670877893158180036675590763180161642067043298165718112413227004777409077760180936922819361032208193065143845112200036788558204292373620853157261181789582761108465099043 (-418043840654051839380683/108500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2503014487901278890838374813016290450934925662351479937852540845108789028590036997939587982159151409859424065108219104388918901324182450002417670606290957136162852876554468636969834844898556035918704192250253379745542092328331639455524985390747937 (-415996969412915734042069/108500000000000000000000:ℚ) true))))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 961625331885592735468133496950119314620027734554599307966179501994980819254955678696726256894430310308965888302068660028473960428462273906803230758108714586765664540808112109272239891868910611501101732500876926912492090409124867628209229680083074 (-1639027239606894344983/423828125000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2314275401689085326352055521863511918231021879995622656432272341754205513712495974706065629773108306404214655549680636312352734664179143082528561398161641507152079607234429665330325055962985328167487686652469873221002991301638713447520848524230786 (-101621835657289119703567/27125000000000000000000:ℚ) true))))))
  (.split 2 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 915343737678091738987573043508868961749988149756372306912177219724104214686692188975398419465700182495589181758207906609398312908423436115775038711928651553091537654241825111441571985137641944044791247731817708692113871625336420267981999374626946 (-418219795948269502258993/108500000000000000000000:ℚ) true))
  (.split 2 false
  (.split 0 true
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 1755391474253582558693902052750660982893554329745071302357806562819080293932037681758530348680823801499035580086905016809976835290033929025089616279161895921425472101517525041863573755769638584773575800513007409871192673129124020236608211639419170 (-416393526186518299100359/108500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 851529380927274374350348534351313481516274648920657652826085846656683197943902369386071569271805428865246376346440743886810263429641526853102322914232694905513459184037618468428421692127735187222512366553266085866736196874807118249736773972603171 (-209285928489275745838351/54250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2106093687737182383213817436970401421801729753593465637708313519346931097954394682814729354902485471537227830420852948479670985835437766492174851426376142618276697510659529617177752094685876260441356263577151569894331127429220089928514063674183968 (-411810725835944497992543/108500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 243958972157030831531067860993534693648571898482541014166093839235892191047120241011884102138229278337048458180807176703353466755479307859793590506956381534732759872415914817106213359715803568357638403342823705876565305056633747443994009754488963 (-418255612846692002155903/108500000000000000000000:ℚ) true)))
  (.split 1 true
  (.split 0 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 733895005230202734030115888859929378115832144304402301713485835270735960364414958305715134073131288760474581030002527810106040813687732510717259970490724639103028363461720596631243782709389867099982335236607776860762390326559153908660314729840930 (-41834999646156864552771/10850000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 761301742708182160881323174160020266154941087288450360165201068595647274390128285079121462872390864546448186158793306044536667499446161989031941994907888365038102217544619118680837140315321357872610426529626257567997893196721831327775254404170019 (-419230635252602019054853/108500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1192380931479794335697664462648463245981687930107048657451684902817606196671631099145991547246619863139159551787570047101693244810141267520390391954531748834018323039280810574735242786850408582894219858093171836519041277111141667525988641335988513 (-416158074497754292998027/108500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 754239403781164598867086006461594761135054675453590012665903144531139876740766037699379144032248015271512866288454657435810502253896573061762981999461813710872001123839186748146099188906356338014557732246800019153562399980390950864267020634611986 (-52205150356528143458643/13562500000000000000000:ℚ) true)))))
  (.leaf (decodeClippedLeaf 16 507666544638093330940442021538492627342167538330665253647161855807382266813698890561644113660580661466227382369230914498453566824060596859207682006840164316660855330279718957006915252984171524417054063913769750341146833032734219138560706534187275 (-104842923111739048132849/27125000000000000000000:ℚ) true)))))

private theorem cap_checked : ∀ j,ClippedCapPowers.Valid (model.capPower j) (model.caps j) (63/20:ℚ) := by
  decide +kernel

private def supportIndex {n : ℕ} (start : ℕ) (bound : start+n≤473) (j : Fin n) :
    Fin 473 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le bound⟩

private theorem supportThrough32 : ∀ j : Fin 32,((model.core.support (supportIndex 0 (by decide) j)).witness).Valid supportGrid310SharedP127D40N64 (127/87:ℚ) := by
  have packed : ∀ j : Fin 32,((model.core.support (supportIndex 0 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem supportThrough64 : ∀ j : Fin 32,((model.core.support (supportIndex 32 (by decide) j)).witness).Valid supportGrid310SharedP127D40N64 (127/87:ℚ) := by
  have packed : ∀ j : Fin 32,((model.core.support (supportIndex 32 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem supportThrough96 : ∀ j : Fin 32,((model.core.support (supportIndex 64 (by decide) j)).witness).Valid supportGrid310SharedP127D40N64 (127/87:ℚ) := by
  have packed : ∀ j : Fin 32,((model.core.support (supportIndex 64 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem supportThrough128 : ∀ j : Fin 32,((model.core.support (supportIndex 96 (by decide) j)).witness).Valid supportGrid310SharedP127D40N64 (127/87:ℚ) := by
  have packed : ∀ j : Fin 32,((model.core.support (supportIndex 96 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem supportThrough160 : ∀ j : Fin 32,((model.core.support (supportIndex 128 (by decide) j)).witness).Valid supportGrid310SharedP127D40N64 (127/87:ℚ) := by
  have packed : ∀ j : Fin 32,((model.core.support (supportIndex 128 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem supportThrough192 : ∀ j : Fin 32,((model.core.support (supportIndex 160 (by decide) j)).witness).Valid supportGrid310SharedP127D40N64 (127/87:ℚ) := by
  have packed : ∀ j : Fin 32,((model.core.support (supportIndex 160 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem supportThrough224 : ∀ j : Fin 32,((model.core.support (supportIndex 192 (by decide) j)).witness).Valid supportGrid310SharedP127D40N64 (127/87:ℚ) := by
  have packed : ∀ j : Fin 32,((model.core.support (supportIndex 192 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem supportThrough256 : ∀ j : Fin 32,((model.core.support (supportIndex 224 (by decide) j)).witness).Valid supportGrid310SharedP127D40N64 (127/87:ℚ) := by
  have packed : ∀ j : Fin 32,((model.core.support (supportIndex 224 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem supportThrough288 : ∀ j : Fin 32,((model.core.support (supportIndex 256 (by decide) j)).witness).Valid supportGrid310SharedP127D40N64 (127/87:ℚ) := by
  have packed : ∀ j : Fin 32,((model.core.support (supportIndex 256 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem supportThrough320 : ∀ j : Fin 32,((model.core.support (supportIndex 288 (by decide) j)).witness).Valid supportGrid310SharedP127D40N64 (127/87:ℚ) := by
  have packed : ∀ j : Fin 32,((model.core.support (supportIndex 288 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem supportThrough352 : ∀ j : Fin 32,((model.core.support (supportIndex 320 (by decide) j)).witness).Valid supportGrid310SharedP127D40N64 (127/87:ℚ) := by
  have packed : ∀ j : Fin 32,((model.core.support (supportIndex 320 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem supportThrough384 : ∀ j : Fin 32,((model.core.support (supportIndex 352 (by decide) j)).witness).Valid supportGrid310SharedP127D40N64 (127/87:ℚ) := by
  have packed : ∀ j : Fin 32,((model.core.support (supportIndex 352 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem supportThrough416 : ∀ j : Fin 32,((model.core.support (supportIndex 384 (by decide) j)).witness).Valid supportGrid310SharedP127D40N64 (127/87:ℚ) := by
  have packed : ∀ j : Fin 32,((model.core.support (supportIndex 384 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem supportThrough448 : ∀ j : Fin 32,((model.core.support (supportIndex 416 (by decide) j)).witness).Valid supportGrid310SharedP127D40N64 (127/87:ℚ) := by
  have packed : ∀ j : Fin 32,((model.core.support (supportIndex 416 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem supportThrough473 : ∀ j : Fin 25,((model.core.support (supportIndex 448 (by decide) j)).witness).Valid supportGrid310SharedP127D40N64 (127/87:ℚ) := by
  have packed : ∀ j : Fin 25,((model.core.support (supportIndex 448 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem support_checked : ∀ j,((model.core.support j).witness).Valid supportGrid310SharedP127D40N64 (127/87:ℚ) := by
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
  by_cases h473 : j.val<473
  · let offset : Fin 25 := ⟨j.val-448,by omega⟩
    have atIndex : supportIndex 448 (by decide) offset=j := by
      apply Fin.ext
      change 448+(j.val-448)=j.val
      omega
    have valid := supportThrough473 offset
    rwa [atIndex] at valid
  omega

private def packedTree0 : ClippedChartTree 473 38 4 :=
  .split 0 false
  (.leaf (decodeClippedLeaf 16 1174109972854281866368475488036241001540277677411681257859168046743021739303877507354174032910604255218422169266596468084715143153160190254556751746650641087205012318661542492786682478986200051403308889369974681923084334039161551455466273617821952 (-417327636452599170192899/108500000000000000000000:ℚ) true))
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 379210502455085004816718311974948885542345301143554964435804806354011087160722565148040365651824965822138075763983072792598515534562651768061897047648044557220538472915259004964532042682253938173388671212743207464429462531896973024018591377965314 (-13072439901937726849757/3390625000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 647249288920410863891874394347562423930532057950770201690245991211554546793601808386415027256298384901167720078607324006715325662854627423727870004916059722880682921249604820304027231878523690361151946128897292912913357108420576995279667411996931 (-20754522106207102663129/5425000000000000000000:ℚ) true)))

private theorem packedTree0OK : packedTree0.checkList model (((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 2 false false)=true := by
  decide +kernel

private def packedTree1 : ClippedChartTree 473 38 4 :=
  .split 0 false
  (.leaf (decodeClippedLeaf 16 366497255718583575135741579676231456326249705308029495779644490447705165508505806429040798237080531112703891811194199218677498772429639528818868570199809376485409627002961932764004554753324380384814806971445509947988409231974646343926308433002752 (-521781270028378090043/135625000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 568155385472100069421604212646509278915894166082593584222513035476683815119340608793721948094719096074456733610716640668141291686600599709169624556460514460278679129359260299604892078953684933132776332228092446011189429356773081595960968355729667 (-207115386560697105654913/54250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 395670261660266343376627916966170922915854572144543255644987184960300185654313943023319691900353328794024400675769335100426076330226921175571962414336065572896995756598331147610089467739764439932967630807216114793987088280793749519422909672644866 (-209172713907903302996897/54250000000000000000000:ℚ) true)))

private theorem packedTree1OK : packedTree1.checkList model (((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 2 false true)=true := by
  decide +kernel

private def packedTree2 : ClippedChartTree 473 38 4 :=
  .split 2 false packedTree0 packedTree1

private theorem packedTree2OK : packedTree2.checkList model ((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 2 true false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree0OK,packedTree1OK⟩

private def packedTree3 : ClippedChartTree 473 38 4 :=
  .leaf (decodeClippedLeaf 16 576334252159585920852609821640390969655101162280637447314559599908869781963954368437769118850623017930461079461659271942250160264059415763445405970725974495238020869481319780918314877312450673472993971195054363517495693378576913489052719484297473 (-7457509089020923707879/1937500000000000000000:ℚ) true)

private theorem packedTree3OK : packedTree3.checkList model ((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 2 true false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree4 : ClippedChartTree 473 38 4 :=
  .split 1 true packedTree2 packedTree3

private theorem packedTree4OK : packedTree4.checkList model (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree2OK,packedTree3OK⟩

private def packedTree5 : ClippedChartTree 473 38 4 :=
  .leaf (decodeClippedLeaf 16 20151104991782189746156369709818838319968496378485110433729062772291663942863681380425191347600361623284680848774225744146554246970364611938199021506454549725805371876818347562064950833311610111084693165275543935376833758441000798619644797055106 (-83361696141074302779241/21700000000000000000000:ℚ) true)

private theorem packedTree5OK : packedTree5.checkList model (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree6 : ClippedChartTree 473 38 4 :=
  .split 2 true packedTree4 packedTree5

private theorem packedTree6OK : packedTree6.checkList model ((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 0 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree4OK,packedTree5OK⟩

private def packedTree7 : ClippedChartTree 473 38 4 :=
  .split 1 true
  (.split 0 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 698606909114941443430098112688765734196841570772315021277020866978819736641140183556585635099990856514795647727960219818226871467996126379920768638805496146273930127624077837503028226516205922916775971687784757009633881450212652379359893220208908 (-207225166684229695967281/54250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 542074254472763074194187896026111900112396147419266130214188584742055083560801320013796019515427915796880758998645602357606098941763046418562739264300726618109968901868043132217744563727589451123374099337478993252747555534223708344666119735234828 (-83799173080013992676987/21700000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 614715916267732688352518698860131955608751783541854639204170207942087576410149234012265288623944638975932377535264715447008084772533794442055352723678346264784365310577396039775567779409408928452025818569054053728168596949583894961458093943161102 (-418696318978318083608331/108500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 719256603748589582735003372949827763281034628513181277469981955040574842893201009788972840202000800147393913765322909915037779878823730356670552832440849881415722494048901960017506937288484242813300821631190537835323961940756522139986355025707280 (-52123065036355029483/13562500000000000000:ℚ) true))

private theorem packedTree7OK : packedTree7.checkList model ((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 0 false true).bisect 2 true false).bisect 2 false false)=true := by
  decide +kernel

private def packedTree8 : ClippedChartTree 473 38 4 :=
  .split 1 true
  (.split 0 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1064860338790311478151723681890176710941155887861042606712392940984952323639194909882266232883292985699203557410230463768263166167942882162014744471871233403291710156978397256962760419480257832844154256063619813608294135902378300295766243727491202 (-20649647500129412119009/5425000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 723020932318333257033387608963491709011882146070216492541230189373190175864491131063446668748687489480686755146979368256610503982726562081513998828823864237337239214289419370089851419579019739453887044415799510644748808658069747753345527884206348 (-2618522106930446404197/678125000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1004575132865821225631365333762893751953538823813702227403613325621495986914721305487726212155415796841168552544267091437635019145107124408901073065247385094908317045615587861182456970308607871072074908741029860980470807279307788806069085406888206 (-417597983440057539616873/108500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 955653864491635561664137095799991602850382339010381444379805869572890701489734655218999202070534670848597217778185801346626606589417947868590515578341190267501591957030420487451607529950855536947849258333230999490558971836146335182423337395433735 (-209198636638266691628999/54250000000000000000000:ℚ) true))

private theorem packedTree8OK : packedTree8.checkList model ((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 0 false true).bisect 2 true false).bisect 2 false true)=true := by
  decide +kernel

private def packedTree9 : ClippedChartTree 473 38 4 :=
  .split 2 false packedTree7 packedTree8

private theorem packedTree9OK : packedTree9.checkList model (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 0 false true).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree7OK,packedTree8OK⟩

private def packedTree10 : ClippedChartTree 473 38 4 :=
  .leaf (decodeClippedLeaf 16 1298013688652554852241093628361674894614481638014888577515428891855366283158777129431014542975481674870695900568608086819132461343479366634878417889459690793022922656794186392185279524546998929925234250485420375511273127650478739102632994811211906 (-209663214753286614074723/54250000000000000000000:ℚ) true)

private theorem packedTree10OK : packedTree10.checkList model (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 0 false true).bisect 2 true true)=true := by
  decide +kernel

private def packedTree11 : ClippedChartTree 473 38 4 :=
  .split 2 true packedTree9 packedTree10

private theorem packedTree11OK : packedTree11.checkList model ((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree9OK,packedTree10OK⟩

private def packedTree12 : ClippedChartTree 473 38 4 :=
  .split 0 false packedTree6 packedTree11

private theorem packedTree12OK : packedTree12.checkList model (((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree6OK,packedTree11OK⟩

private def packedTree13 : ClippedChartTree 473 38 4 :=
  .split 0 false
  (.leaf (decodeClippedLeaf 16 1054025258134715022720199318340228619837277863643606777318468011348166110215753853678692564952398568586271844619002541763292451830673125368098980292106765949146124879567324412832016100050888113940192893663225623118292928349679055792786126460465282 (-415782249535313242334957/108500000000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2739755281622274975808992511060635022706375608692361719267714910536644427912857923705789423499069374542238976659651631384164037986543026618849055317614505255536215469747280986305494674293492231543587089027684883030767391013942732974459049960333586 (-845698278928495113819/218750000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2775557596256808991029286628524955057173962845692952577748157844812733358037744139074218114038429517916366030021836421346202037792281063195424191680325863556132816512263937628059511683356931514036649095403021714612856367586874889845026391235145858 (-51686650842582790060567/13562500000000000000000:ℚ) true)))

private theorem packedTree13OK : packedTree13.checkList model (((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true true)=true := by
  decide +kernel

private def packedTree14 : ClippedChartTree 473 38 4 :=
  .split 0 true packedTree12 packedTree13

private theorem packedTree14OK : packedTree14.checkList model ((tailRatioRanges (1:ℚ)).bisect 1 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree12OK,packedTree13OK⟩

private def packedTree15 : ClippedChartTree 473 38 4 :=
  .split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3248375768356591448292946983368241449532845744808384190054505214818208346662551596760374858428211719292438881399878531697290337967283176074628730440510143588787721322421983584901942776051664412191997470031464401451888663671734391140318023657160833 (-10309776120559497152621/2712500000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1770086710139463072127471809669016235877690037552773833276524705302033265870989647031078112215163078796739521148409475287404331591230490383725830210291145480777983270855302116130114201361231101283380711713419949786683910007632342097837227610657027 (-29814710179294791076931/7750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3315770744670140213592301869070431585213401247383521555776176898609708270075322832397959151283180103677049299876972044520038836178146747878747235370852177138976181252057428484452963827776787722456219685832710664995571075362812014577409580139380994 (-103590265952864169083061/27125000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 2952682277626563410658664373867018282854074940290106892653156408059584895911304719083782742618719108248530949093461376011427958313992779095411242323677826211014005047062409670942765393609306669782111087421824660835724639489547312609354170939818241 (-26221703272234029280667/6781250000000000000000:ℚ) true))

private theorem packedTree15OK : packedTree15.checkList model (((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 false false).bisect 2 true false)=true := by
  decide +kernel

private def packedTree16 : ClippedChartTree 473 38 4 :=
  .split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2890381664339735928866294117073284727544667587817831242410003368656841555227828055511877311241755109726803227090843704952178712404340923892339301078401866225233622578934920921087805820288616015006581303224198075216761689376836780303231084841742465 (-102619607707294733592283/27125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3088209540740189848432234117209127809825231409134437563171071557188105191964838450611895095351879852145843750744418151342773507316704021480208774637910828708593448344506596371609126715051352972319662177769202823021843636080963788191195051990589699 (-209375439215467945943307/54250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2519980338983143626825053333750892295571097030891635426947447508496149771068710175370522007800021919564803374755428032673738619472806394009687699750279146041329168701278144652034077429952634444891172592418085835861588705826093691860435799730635009 (-10395293897786816967471/2712500000000000000000:ℚ) true))

private theorem packedTree16OK : packedTree16.checkList model (((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 false false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree17 : ClippedChartTree 473 38 4 :=
  .split 2 true packedTree15 packedTree16

private theorem packedTree17OK : packedTree17.checkList model ((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree15OK,packedTree16OK⟩

private def packedTree18 : ClippedChartTree 473 38 4 :=
  .split 1 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 1858250702079304571675818215931905249589278684600131289220065999510086332451278686285652163894658335214771127406195270862859928025263626037284072105468542090273769031190071961208031933992916491288904334972782507192631890687803293607326377214419200 (-3685809942200934102571/968750000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1648012817317456684292051390804964181279588869089642691347714601043545656776433732524985805328469932306702528214638566506662899006862499482008189844304366652720393408167767399945944256203081537639355134053528849024953256820329209523482286529339651 (-13107395414311588698657/3390625000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3270418973818986065413165125546477895338361165216468646279823508706578280810083645261673352710807054842147145620195342357371182522225760588685311546931683540848601863850881752325475810539859627878680384167835327172141661924671536531132292229153025 (-52135870158028592499787/13562500000000000000000:ℚ) true))

private theorem packedTree18OK : packedTree18.checkList model (((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 false true).bisect 2 true false)=true := by
  decide +kernel

private def packedTree19 : ClippedChartTree 473 38 4 :=
  .split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2413961357911903700440200833286077465157404310712205422424165390289334552582952903746508801377317696843758021945705381621388425973095429311655223594940810168332275909598060843029381181596494321973023776790697201476775646486899991657339798396485761 (-1340316094165490977027/350000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1405289173693490914180162684389308273550291338881880918073583273116562498156413150126294901068134555493247325592227519704719845303526257901777661448477658668255177004510349397306725452203454436772881957653320541104605151830766246835474782020849923 (-209059618753103367086881/54250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2298873981399672645542071102921159771630617588263174755902679945016726157548445168305700503889754553659044684004071678730374307340520508686206494665892172051299900543186937520722460780981541513266050551954655165234215496251106465669883245882491138 (-104877582862829435036221/27125000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 2156787658167122544782733935405648641218160625448506176165098453787791622134367689610719487470742580180854546961153192756801499874466818823298641714808167528665438597205920691307688475043040892939466326720575117648257225301900439533351638075797761 (-419345602096761182267339/108500000000000000000000:ℚ) true))

private theorem packedTree19OK : packedTree19.checkList model (((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 false true).bisect 2 true true)=true := by
  decide +kernel

private def packedTree20 : ClippedChartTree 473 38 4 :=
  .split 2 true packedTree18 packedTree19

private theorem packedTree20OK : packedTree20.checkList model ((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree18OK,packedTree19OK⟩

private def packedTree21 : ClippedChartTree 473 38 4 :=
  .split 2 false packedTree17 packedTree20

private theorem packedTree21OK : packedTree21.checkList model (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true false).bisect 0 false false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree17OK,packedTree20OK⟩

private def packedTree22 : ClippedChartTree 473 38 4 :=
  .leaf (decodeClippedLeaf 16 2296486050824760128856548457109139248265256928024199695735472736978761786703333374801127093812549187838825495239910611343887218917990243160857808758301998610027096663936383233995226934182283423985717295249827176106778851747053824556200931000402177 (-104899501820736896664341/27125000000000000000000:ℚ) true)

private theorem packedTree22OK : packedTree22.checkList model (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true false).bisect 0 false false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree23 : ClippedChartTree 473 38 4 :=
  .split 1 true packedTree21 packedTree22

private theorem packedTree23OK : packedTree23.checkList model ((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true false).bisect 0 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree21OK,packedTree22OK⟩

private def packedTree24 : ClippedChartTree 473 38 4 :=
  .split 1 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2139095800966946898603153203255840328273449375798746720559229633547996734620050924176411641893282673224721829554306996852561935777854835138109143977017059366897157847420993575031252337386168674432915044042738584612045477700401813041572197330727043 (-41692650407757489246481/10850000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1270163111463887177667531472129578831664634600061119874359435127506095001011207425120300459532888869291290586272516697015272630272702767406791638075019736782423967394800843752150094648352550170477519374460175178751954381246288635554420923524329601 (-208985193597302374804653/54250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3288495674430278156196591950735828946138007682406303274686496743550592036735916417657148524822495974421845081791550330392604382944535646311454497614541555646086508649155256242450824573714168693355408617674766468134140212975143227008996342276628611 (-104471691326628456259493/27125000000000000000000:ℚ) true))

private theorem packedTree24OK : packedTree24.checkList model ((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true false).bisect 0 false true).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 0 true false)=true := by
  decide +kernel

private def packedTree25 : ClippedChartTree 473 38 4 :=
  .split 0 false
  (.leaf (decodeClippedLeaf 16 1684061197312723051192666808997421273790933249194464446148937776368201564441370068459125010261275126062886630110152197105904211245402163129590571480417494316786305625646901494064655758686639381943047080334955246363089885514758347897690623619776795 (-83916715890673024757787/21700000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1324393604001734158824934025015082422950912760820462484434598655244165476575752331607659045859096711457359091429366625903709891678021280284264310376939066050621032812514911523628569755265496026349909452847523697079605913879586970439935362775638300 (-415760424158015490320107/108500000000000000000000:ℚ) true))

private theorem packedTree25OK : packedTree25.checkList model (((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true false).bisect 0 false true).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 0 true true).bisect 1 true false)=true := by
  decide +kernel

private def packedTree26 : ClippedChartTree 473 38 4 :=
  .split 0 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1071138144144211090935650244936474597730169248384007207722059694508046847078354014127752681054722308256341291319135670388737021715264682954348597708276594853421779993981309719369449998757657509616237939658713834086847773824630426517838645607624987 (-208101413462226961174507/54250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3129483794718706027364627864814824047644562278519346387055165849354951419575776603279492015067378682991315983927875561396833064673913114192616079054721157736409727267208626608490424793316538343500136688751211630852083537968752154660348311031808131 (-59718687347901650481681/15500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1197143300319165162164936068861964523766806550537318734575219763028278157236450399606039019292156807088089738473759899545945885736007490606411129595623516131874024160837311614488076845184528881181438133903760577853096400533677950784242417455165724 (-16768504613808658970961/4340000000000000000000:ℚ) true))

private theorem packedTree26OK : packedTree26.checkList model (((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true false).bisect 0 false true).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 0 true true).bisect 1 true true)=true := by
  decide +kernel

private def packedTree27 : ClippedChartTree 473 38 4 :=
  .split 1 true packedTree25 packedTree26

private theorem packedTree27OK : packedTree27.checkList model ((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true false).bisect 0 false true).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 0 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree25OK,packedTree26OK⟩

private def packedTree28 : ClippedChartTree 473 38 4 :=
  .split 0 true packedTree24 packedTree27

private theorem packedTree28OK : packedTree28.checkList model (((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true false).bisect 0 false true).bisect 2 true false).bisect 1 true false).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree24OK,packedTree27OK⟩

private def packedTree29 : ClippedChartTree 473 38 4 :=
  .split 0 false
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 2252441861975734833833985275361632356782439195840616803968621893864514530871928931949075772267551976936137793731250383914845524884758516936308979851902798124861006228691295472313321719288739300788717791173257712527674643557300089285805681552224524 (-20978038714284644454181/5425000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1381959718665766196045456880957046238982039657373600828224746380221056784347439959970534850256899590427372059658128281829252705476899864929596766775980364282273824986439043857795114506527247671153016019692314951145642257893452006766717199028760844 (-209019852584175211327761/54250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3192234420838959383030211524863835131497326258969354935067355741310495364613629984860289234373157088475660619953344384056513327861268842544935646045475290338424896656013780720712932063521848248281348954524518613875026313274338232626193902919004428 (-417243203696894638840953/108500000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 1291186944219854975156884589792848083259308649088790699955007417799460674232026110187150919548686188871843389880227646791853543279085340983530447004556277564876934118556278123086089983824364548992430898038838121512726916292577916842676443032699150 (-104788115829121468278729/27125000000000000000000:ℚ) true))

private theorem packedTree29OK : packedTree29.checkList model (((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true false).bisect 0 false true).bisect 2 true false).bisect 1 true false).bisect 2 false true)=true := by
  decide +kernel

private def packedTree30 : ClippedChartTree 473 38 4 :=
  .split 2 false packedTree28 packedTree29

private theorem packedTree30OK : packedTree30.checkList model ((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true false).bisect 0 false true).bisect 2 true false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree28OK,packedTree29OK⟩

private def packedTree31 : ClippedChartTree 473 38 4 :=
  .split 0 true
  (.leaf (decodeClippedLeaf 16 2483666801226444445187092629012056551652541324284184067804542285202889210361200101993154472226935080317609879346191190958878630244147092208377615681025925935193913400000983387076746295014934169251920870498212869444583942362876679268966019436843139 (-104232253561930100007567/27125000000000000000000:ℚ) true))
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2684903752099571275972703849639928923475044648636632041449828809685623141278876515197115730517575005200975852250609880651716356552224375547085013187356148832938540352094928978437904520972734581017514104349033360648755712151214823429833536188784771 (-20919975128282233661607/5425000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1406415390912432184122676781962114449899114410416560342508167464820866824858205378664272046932014635368941832744674627675038799125036421777762204126112446348958659529922017181498609273767385182894679359711612823000802183870173651886858876252754206 (-26118481186385291818711/6781250000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2347608076524972987926608067401423314914951914912766149754659085698509845192541841575266603043183229958732131844342548320844645149177759738517041031621463597755330798715498273549893049558146015316501869071506927784982549823802942371476192618840343 (-103319743677058924449521/27125000000000000000000:ℚ) true)))

private theorem packedTree31OK : packedTree31.checkList model (((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true false).bisect 0 false true).bisect 2 true false).bisect 1 true true).bisect 2 false false)=true := by
  decide +kernel

private def packedTree32 : ClippedChartTree 473 38 4 :=
  .split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2474226924450134044518483672297873441502699004615967274964480353578994035874537291387253705600141254419889276239295700923950301699414262540267263461191939968074208575245140438173969307080099902713538598891854852624075272274540404998022109137760387 (-10356206762213703700593/2712500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1394522388091969016262417965853637671936894045033946157706670358945269275241644369524703599015001484091769764402316486286163938670860855716374494327098840022559890433701660947886800947974238063170044668466420304833195368051600554601901925991010433 (-10443198311535905060263/2712500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2253417241415063509025519212058870904277359618046481513899035416752671788895129096976996860472201872053211419460696226410803638179494362597129315300926715971049770295853161922633554202756652250722803901578653729028525472935629764216033074164732033 (-103620538989544731818017/27125000000000000000000:ℚ) true))

private theorem packedTree32OK : packedTree32.checkList model ((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true false).bisect 0 false true).bisect 2 true false).bisect 1 true true).bisect 2 false true).bisect 0 true false)=true := by
  decide +kernel

private def packedTree33 : ClippedChartTree 473 38 4 :=
  .split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 1710011676904265592185469139742209143908532779161991380551116323997012948231805841585665454741373068708646782931112301677973907660584916551981175855057383656351034560616220832978618871756962513028514866636407387005958540190645918447728742343483523 (-26132900615885710653627/6781250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1523069672675595641051352321977121884112327619243206680214870274678720985243779549330443425848012038846332923481471094953325670077604804115860931157680070914940667896396186876342742264605261551484901166357966232674523712160633874407808313654817054 (-104459228257951035899211/27125000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2437101998734065525713777891909319421282212621809027207546211458247621091987796217993487687333661441732196842069852153125015460750072460012017849217322071804219663072026935307070386053813313552586375263672904325739020547116640543282747099901579395 (-103892466768684381024059/27125000000000000000000:ℚ) true))

private theorem packedTree33OK : packedTree33.checkList model ((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true false).bisect 0 false true).bisect 2 true false).bisect 1 true true).bisect 2 false true).bisect 0 true true)=true := by
  decide +kernel

private def packedTree34 : ClippedChartTree 473 38 4 :=
  .split 0 true packedTree32 packedTree33

private theorem packedTree34OK : packedTree34.checkList model (((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true false).bisect 0 false true).bisect 2 true false).bisect 1 true true).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree32OK,packedTree33OK⟩

private def packedTree35 : ClippedChartTree 473 38 4 :=
  .split 2 false packedTree31 packedTree34

private theorem packedTree35OK : packedTree35.checkList model ((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true false).bisect 0 false true).bisect 2 true false).bisect 1 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree31OK,packedTree34OK⟩

private def packedTree36 : ClippedChartTree 473 38 4 :=
  .split 1 true packedTree30 packedTree35

private theorem packedTree36OK : packedTree36.checkList model (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true false).bisect 0 false true).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree30OK,packedTree35OK⟩

private def packedTree37 : ClippedChartTree 473 38 4 :=
  .split 0 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1970455047944982197850574168693300229888891263188249612510467276790692067428883102874422017330532168280100139553141312486773846569692004151754923507695471527682316560688564089618947856403579481312310441926511704772295860500114648591935544590344460 (-5210276627276235106127/1356250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2951998024739252282559839429062533475914790859891914172432537963407432794505915205449333074311606765375163119460751039874048659236836759662534320841783922200245277881818033755315942032563920909676856623811994390536748778939349146052321069655138573 (-41566362600241233383067/10850000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1769391283118590785965895563698368945243764011920892407991903546119448887844226428939169019364338371431013120077114461873033858346287246699927235630818845997129550153053581406275406393452737279812795630847549416620100697442803773057638553934909711 (-208668427055426634390441/54250000000000000000000:ℚ) true))

private theorem packedTree37OK : packedTree37.checkList model (((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true false).bisect 0 false true).bisect 2 true true).bisect 1 true false).bisect 2 false false)=true := by
  decide +kernel

private def packedTree38 : ClippedChartTree 473 38 4 :=
  .split 1 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1200060869196726378550204333747501656321371399664950066451721381351691734737039942279581112236624624465830383532513079989083496181163267086583052968104573231845695677865105098956137337099596411232994210459409577990355221808451355792142088838209804 (-104148776905613950738243/27125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2072224394021036135480745984148529310649376856376443419664948694922194326873612406803853171301116812690181462250730266848678277163466807963505112990301891169922301876529613260914780414602760735864864501611145119985748692029429343946170112968278284 (-208764450637299431655523/54250000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1378312132442461430444360891054397369476062840722772261608875780552109664824185015951744842665794623376690272821452991887790230664015046424838597026381596607586365829516439293902196758903911194697072436334807840260688446161603234578982890610098444 (-2078059460276293736359/542500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2099636783683124715828814451738894158297609021381488450813472662901880212316808451585992257328607228751262637332024023910080592053324251234942030395530740409894850211516160532355297518026749122314929974784547876433933479800641159282566730259443980 (-13090303804509639350579/3390625000000000000000:ℚ) true)))

private theorem packedTree38OK : packedTree38.checkList model ((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true false).bisect 0 false true).bisect 2 true true).bisect 1 true false).bisect 2 false true).bisect 0 false false)=true := by
  decide +kernel

private def packedTree39 : ClippedChartTree 473 38 4 :=
  .leaf (decodeClippedLeaf 16 984645245180816163891086526377679655278572112348347612882711308116393924347694607085095385828608863569121166543710942499602651286613997031005016740690393882463446122321387820423418785972303081435368034239319406854859252278720528575192046837743886 (-209119232888247866395453/54250000000000000000000:ℚ) true)

private theorem packedTree39OK : packedTree39.checkList model ((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true false).bisect 0 false true).bisect 2 true true).bisect 1 true false).bisect 2 false true).bisect 0 false true)=true := by
  decide +kernel

private def packedTree40 : ClippedChartTree 473 38 4 :=
  .split 0 false packedTree38 packedTree39

private theorem packedTree40OK : packedTree40.checkList model (((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true false).bisect 0 false true).bisect 2 true true).bisect 1 true false).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree38OK,packedTree39OK⟩

private def packedTree41 : ClippedChartTree 473 38 4 :=
  .split 2 false packedTree37 packedTree40

private theorem packedTree41OK : packedTree41.checkList model ((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true false).bisect 0 false true).bisect 2 true true).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree37OK,packedTree40OK⟩

private def packedTree42 : ClippedChartTree 473 38 4 :=
  .leaf (decodeClippedLeaf 16 1008991311940241104725637932578521782869944665672807214012847953992811690883413546957215294836234342352270636176456240215837873002872685638323334627767958185459109444056623263888401169020100869285427846328214713991107208328059727004585517339984144 (-168668434985534664767/43750000000000000000:ℚ) true)

private theorem packedTree42OK : packedTree42.checkList model (((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true false).bisect 0 false true).bisect 2 true true).bisect 1 true true).bisect 2 false false)=true := by
  decide +kernel

private def packedTree43 : ClippedChartTree 473 38 4 :=
  .split 0 true
  (.leaf (decodeClippedLeaf 16 2173411539086918998253028179264798397556127221402919414385594723176229080598455582449787169215904223058024245143081753568968499805002569032769444416264923280421962819546834618356126282572546063401342944755912146782205733957329115970366788450795802 (-26199674386226347513489/6781250000000000000000:ℚ) true))
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 1939073079893888249910512906678254258274048963631493036395251591373672774324017278302142455849597161051418602839229880194469325087778619209501272029104151026942370302676102327431581940836897728362955677512757246052820046438170962658105901927260443 (-206977544112826923039099/54250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 834217314033527581623900628181460516605874041960517892358161746685374313358394343840554523837135508653096206881301211761322100853950856167643598547123055537886434220261188769712157707499250953797481132983634424806789360211108702307061084151505025 (-416394554537667069262663/108500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1574608058573892779112927001071718605354560158014565881392394439949801449867257026999159904407496084415915887182123154932813580579236142929988172871719681527792471747329037909300456225715020364090837255176967393339731887315205344200661908238713119 (-2574631999728990767903/678125000000000000000:ℚ) true)))

private theorem packedTree43OK : packedTree43.checkList model (((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true false).bisect 0 false true).bisect 2 true true).bisect 1 true true).bisect 2 false true)=true := by
  decide +kernel

private def packedTree44 : ClippedChartTree 473 38 4 :=
  .split 2 false packedTree42 packedTree43

private theorem packedTree44OK : packedTree44.checkList model ((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true false).bisect 0 false true).bisect 2 true true).bisect 1 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree42OK,packedTree43OK⟩

private def packedTree45 : ClippedChartTree 473 38 4 :=
  .split 1 true packedTree41 packedTree44

private theorem packedTree45OK : packedTree45.checkList model (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true false).bisect 0 false true).bisect 2 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree41OK,packedTree44OK⟩

private def packedTree46 : ClippedChartTree 473 38 4 :=
  .split 2 true packedTree36 packedTree45

private theorem packedTree46OK : packedTree46.checkList model ((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true false).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree36OK,packedTree45OK⟩

private def packedTree47 : ClippedChartTree 473 38 4 :=
  .split 0 false packedTree23 packedTree46

private theorem packedTree47OK : packedTree47.checkList model (((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree23OK,packedTree46OK⟩

private def packedTree48 : ClippedChartTree 473 38 4 :=
  .split 2 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 938181478735254627794033129544524078723526021281246849079912650905217540306828163497814859528109277925645462082006257889749425760673674772078314386759862381351208341781588313427672188107773860892559738778383399434366205764606571070902916776632450 (-207882591367778957710277/54250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3180647026664360260438792607260959736041982707501066414525557704779789527161965816695926587054133089913822016244601685899070892045575238620032444689357999616253030858479415531493092080762964403847909033817919969169345408538426492279803494039920770 (-25975520229444997552883/6781250000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1103834101742552950338053475098628001022958900768450577541431953687182620978655997827831050900560917149748231578943431676802376988075677107024794309772262153968000097447022142532797265441171429595871076386077449497176084738108464304022718968598658 (-2607004967982183381891/678125000000000000000:ℚ) true))

private theorem packedTree48OK : packedTree48.checkList model ((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true true).bisect 1 true false).bisect 2 false false).bisect 0 false false)=true := by
  decide +kernel

private def packedTree49 : ClippedChartTree 473 38 4 :=
  .split 0 false
  (.leaf (decodeClippedLeaf 16 988133033480114711590626031084122394453133529945748464733969718995419593607744074922109287604535624639535442805778276071522189688555664769046698612478992944063363261736400277800801305235787688055377720956266506770557084371024953684073630460883234 (-418419223019696172921709/108500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 933041689860209750281493498846853073699602455343091168800013837199269466144836242251698083166294067624978733209305291133345379815075493901410012623678280560531898679701671027094446393453075168455316552950356404979716284400821637181172352840462627 (-41392865939640012317377/10850000000000000000000:ℚ) true))

private theorem packedTree49OK : packedTree49.checkList model (((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true true).bisect 1 true false).bisect 2 false false).bisect 0 false true).bisect 0 true false).bisect 2 true false).bisect 1 true false)=true := by
  decide +kernel

private def packedTree50 : ClippedChartTree 473 38 4 :=
  .split 0 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 486232837369954063813773318226749769816808873053887047590872319316780105238061160327872206749860357059621659050851621074529501605586627102234349355919074536887671503729933105212197277680162406975730140909941777712573727392768165610355394376823074 (-207975194917812817706087/54250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1673561679274075322987788856370747838425871724976815145233117543424700898403001074657637020918836556488016466575233120570940614989359561146391416807300442729275745365656147146239365089473267205845376007847723072157226714999242538562886961181327650 (-416692124601161066686417/108500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 610264547789020470442743311926183417457311734066987083290601794672937031805384270064085211506930792635658898415704122614035122877331412345396254238396232502238727177286322651451505278589887748205488795201841647687457892811297447937102989255401763 (-104817061542940069987959/27125000000000000000000:ℚ) true))

private theorem packedTree50OK : packedTree50.checkList model (((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true true).bisect 1 true false).bisect 2 false false).bisect 0 false true).bisect 0 true false).bisect 2 true false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree51 : ClippedChartTree 473 38 4 :=
  .split 1 true packedTree49 packedTree50

private theorem packedTree51OK : packedTree51.checkList model ((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true true).bisect 1 true false).bisect 2 false false).bisect 0 false true).bisect 0 true false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree49OK,packedTree50OK⟩

private def packedTree52 : ClippedChartTree 473 38 4 :=
  .leaf (decodeClippedLeaf 16 976337185713693188533792669557085663224473370063096314960609846117055290316999930928457804774377749977216462729645265913967122935660856106591143652490467884109480106578736187516114047980234006990516934189071783137961177920979361705737764615954562 (-5985571133425335847417/1550000000000000000000:ℚ) true)

private theorem packedTree52OK : packedTree52.checkList model ((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true true).bisect 1 true false).bisect 2 false false).bisect 0 false true).bisect 0 true false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree53 : ClippedChartTree 473 38 4 :=
  .split 2 true packedTree51 packedTree52

private theorem packedTree53OK : packedTree53.checkList model (((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true true).bisect 1 true false).bisect 2 false false).bisect 0 false true).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree51OK,packedTree52OK⟩

private def packedTree54 : ClippedChartTree 473 38 4 :=
  .leaf (decodeClippedLeaf 16 943734971021381871564833207262972084643980542647960924672867710920643697608878822371764131868899987846959653166477096486931314727057041575950065414303862887236086576902582447503826438535152744452997705875406928709851646194673152147793504844214561 (-20942629855708071641149/5425000000000000000000:ℚ) true)

private theorem packedTree54OK : packedTree54.checkList model (((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true true).bisect 1 true false).bisect 2 false false).bisect 0 false true).bisect 0 true true)=true := by
  decide +kernel

private def packedTree55 : ClippedChartTree 473 38 4 :=
  .split 0 true packedTree53 packedTree54

private theorem packedTree55OK : packedTree55.checkList model ((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true true).bisect 1 true false).bisect 2 false false).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree53OK,packedTree54OK⟩

private def packedTree56 : ClippedChartTree 473 38 4 :=
  .split 0 false packedTree48 packedTree55

private theorem packedTree56OK : packedTree56.checkList model (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true true).bisect 1 true false).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree48OK,packedTree55OK⟩

private def packedTree57 : ClippedChartTree 473 38 4 :=
  .split 2 true
  (.leaf (decodeClippedLeaf 16 1335597222689404192170916111043577453585299322046428929560609076620158222272978858916365504193368841225328825574844158493909353962150830451320719324896750172892086810097956686653051654589319501237592722007970409965229170920209858349820948043907202 (-209703395257072781194203/54250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 755978869952478944387333946962403098889457124784734615826134926254094429663690864693459287855695080476691246164173167918583664452820773468366523701157679088603851782133898983182012570390115233493715698529503715070249352246472920470024605020577922 (-208927309027937437373061/54250000000000000000000:ℚ) true))

private theorem packedTree57OK : packedTree57.checkList model ((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true true).bisect 1 true false).bisect 2 false true).bisect 0 false false)=true := by
  decide +kernel

private def packedTree58 : ClippedChartTree 473 38 4 :=
  .split 1 true
  (.leaf (decodeClippedLeaf 16 1265365449032498550231806143142608873040164460396413875197344686238680493064675754349102062456022737809430250363350603467969609825349279052738090430333148782101998964367926662129386854986944260827156108913132452511234047711575697188385222659096850 (-29886280362301990262509/7750000000000000000000:ℚ) true))
  (.split 0 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 816762640190484104259623992289458889789529984365877683673590400795125433185181095479011970504721200180490259481720635320196254516926864693668522462292935872029173669096801957447142345923301686228894700734095403113060092355660922434331105179103522 (-2707232286148538221921/700000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1525194164586546745940668997904362815961453568959632434766759205802868200840622670877893158180036675590763180161642067043298165718112413227004777409077760180936922819361032208193065143845112200036788558204292373620853157261181789582761108465099043 (-418043840654051839380683/108500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2503014487901278890838374813016290450934925662351479937852540845108789028590036997939587982159151409859424065108219104388918901324182450002417670606290957136162852876554468636969834844898556035918704192250253379745542092328331639455524985390747937 (-415996969412915734042069/108500000000000000000000:ℚ) true)))

private theorem packedTree58OK : packedTree58.checkList model (((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true true).bisect 1 true false).bisect 2 false true).bisect 0 false true).bisect 2 true false)=true := by
  decide +kernel

private def packedTree59 : ClippedChartTree 473 38 4 :=
  .split 0 true
  (.leaf (decodeClippedLeaf 16 961625331885592735468133496950119314620027734554599307966179501994980819254955678696726256894430310308965888302068660028473960428462273906803230758108714586765664540808112109272239891868910611501101732500876926912492090409124867628209229680083074 (-1639027239606894344983/423828125000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2314275401689085326352055521863511918231021879995622656432272341754205513712495974706065629773108306404214655549680636312352734664179143082528561398161641507152079607234429665330325055962985328167487686652469873221002991301638713447520848524230786 (-101621835657289119703567/27125000000000000000000:ℚ) true))

private theorem packedTree59OK : packedTree59.checkList model (((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true true).bisect 1 true false).bisect 2 false true).bisect 0 false true).bisect 2 true true)=true := by
  decide +kernel

private def packedTree60 : ClippedChartTree 473 38 4 :=
  .split 2 true packedTree58 packedTree59

private theorem packedTree60OK : packedTree60.checkList model ((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true true).bisect 1 true false).bisect 2 false true).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree58OK,packedTree59OK⟩

private def packedTree61 : ClippedChartTree 473 38 4 :=
  .split 0 false packedTree57 packedTree60

private theorem packedTree61OK : packedTree61.checkList model (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true true).bisect 1 true false).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree57OK,packedTree60OK⟩

private def packedTree62 : ClippedChartTree 473 38 4 :=
  .split 2 false packedTree56 packedTree61

private theorem packedTree62OK : packedTree62.checkList model ((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true true).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree56OK,packedTree61OK⟩

private def packedTree63 : ClippedChartTree 473 38 4 :=
  .leaf (decodeClippedLeaf 16 915343737678091738987573043508868961749988149756372306912177219724104214686692188975398419465700182495589181758207906609398312908423436115775038711928651553091537654241825111441571985137641944044791247731817708692113871625336420267981999374626946 (-418219795948269502258993/108500000000000000000000:ℚ) true)

private theorem packedTree63OK : packedTree63.checkList model ((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true true).bisect 1 true true).bisect 2 true false).bisect 0 false false)=true := by
  decide +kernel

private def packedTree64 : ClippedChartTree 473 38 4 :=
  .split 0 true
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 1755391474253582558693902052750660982893554329745071302357806562819080293932037681758530348680823801499035580086905016809976835290033929025089616279161895921425472101517525041863573755769638584773575800513007409871192673129124020236608211639419170 (-416393526186518299100359/108500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 851529380927274374350348534351313481516274648920657652826085846656683197943902369386071569271805428865246376346440743886810263429641526853102322914232694905513459184037618468428421692127735187222512366553266085866736196874807118249736773972603171 (-209285928489275745838351/54250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2106093687737182383213817436970401421801729753593465637708313519346931097954394682814729354902485471537227830420852948479670985835437766492174851426376142618276697510659529617177752094685876260441356263577151569894331127429220089928514063674183968 (-411810725835944497992543/108500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 243958972157030831531067860993534693648571898482541014166093839235892191047120241011884102138229278337048458180807176703353466755479307859793590506956381534732759872415914817106213359715803568357638403342823705876565305056633747443994009754488963 (-418255612846692002155903/108500000000000000000000:ℚ) true))

private theorem packedTree64OK : packedTree64.checkList model (((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true true).bisect 1 true true).bisect 2 true false).bisect 0 false true).bisect 2 false false)=true := by
  decide +kernel

private def packedTree65 : ClippedChartTree 473 38 4 :=
  .split 1 true
  (.split 0 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 733895005230202734030115888859929378115832144304402301713485835270735960364414958305715134073131288760474581030002527810106040813687732510717259970490724639103028363461720596631243782709389867099982335236607776860762390326559153908660314729840930 (-41834999646156864552771/10850000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 761301742708182160881323174160020266154941087288450360165201068595647274390128285079121462872390864546448186158793306044536667499446161989031941994907888365038102217544619118680837140315321357872610426529626257567997893196721831327775254404170019 (-419230635252602019054853/108500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1192380931479794335697664462648463245981687930107048657451684902817606196671631099145991547246619863139159551787570047101693244810141267520390391954531748834018323039280810574735242786850408582894219858093171836519041277111141667525988641335988513 (-416158074497754292998027/108500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 754239403781164598867086006461594761135054675453590012665903144531139876740766037699379144032248015271512866288454657435810502253896573061762981999461813710872001123839186748146099188906356338014557732246800019153562399980390950864267020634611986 (-52205150356528143458643/13562500000000000000000:ℚ) true))

private theorem packedTree65OK : packedTree65.checkList model (((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true true).bisect 1 true true).bisect 2 true false).bisect 0 false true).bisect 2 false true)=true := by
  decide +kernel

private def packedTree66 : ClippedChartTree 473 38 4 :=
  .split 2 false packedTree64 packedTree65

private theorem packedTree66OK : packedTree66.checkList model ((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true true).bisect 1 true true).bisect 2 true false).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree64OK,packedTree65OK⟩

private def packedTree67 : ClippedChartTree 473 38 4 :=
  .split 0 false packedTree63 packedTree66

private theorem packedTree67OK : packedTree67.checkList model (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true true).bisect 1 true true).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree63OK,packedTree66OK⟩

private def packedTree68 : ClippedChartTree 473 38 4 :=
  .leaf (decodeClippedLeaf 16 507666544638093330940442021538492627342167538330665253647161855807382266813698890561644113660580661466227382369230914498453566824060596859207682006840164316660855330279718957006915252984171524417054063913769750341146833032734219138560706534187275 (-104842923111739048132849/27125000000000000000000:ℚ) true)

private theorem packedTree68OK : packedTree68.checkList model (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true true).bisect 1 true true).bisect 2 true true)=true := by
  decide +kernel

private def packedTree69 : ClippedChartTree 473 38 4 :=
  .split 2 true packedTree67 packedTree68

private theorem packedTree69OK : packedTree69.checkList model ((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true true).bisect 1 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree67OK,packedTree68OK⟩

private def packedTree70 : ClippedChartTree 473 38 4 :=
  .split 1 true packedTree62 packedTree69

private theorem packedTree70OK : packedTree70.checkList model (((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree62OK,packedTree69OK⟩

private def packedTree71 : ClippedChartTree 473 38 4 :=
  .split 0 true packedTree47 packedTree70

private theorem packedTree71OK : packedTree71.checkList model ((tailRatioRanges (1:ℚ)).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree47OK,packedTree70OK⟩

private def packedTree72 : ClippedChartTree 473 38 4 :=
  .split 1 false packedTree14 packedTree71

private theorem packedTree72OK : packedTree72.checkList model (tailRatioRanges (1:ℚ))=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree14OK,packedTree71OK⟩

private theorem tree_checked : tree.check model (tailRatioRanges (1:ℚ))=true := by
  rw [show tree=packedTree72 from rfl]
  apply ClippedChartTree.check_of_checkList
  exact packedTree72OK

private theorem numeric310Collision205S6Grouped4Support16Fast (p : ℝ) (hL : (63/20 : ℝ)≤p) (hU : p≤(127/40 : ℝ)) (X : Matrix3)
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




private theorem physical310Collision205S6Grouped4Support16Fast (p K : ℝ) (hL : (63/20 : ℝ)≤p) (hU : p≤(127/40 : ℝ)) (X : Matrix3)
    (ordered : OrderedChart p (model.core.parameters.k:ℝ) (model.core.parameters.A:ℝ)
      (model.core.parameters.d:ℝ) X model.core.orders model.core.signs) (failure : tripleDeficit p K X<0) (cut : SmallRowCutAt p K) : False := by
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
  apply numeric310Collision205S6Grouped4Support16Fast p hL hU X chart mainPos ?_ (RatioRanges.start_contains chart)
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
  (∀ (p K : ℝ) (hL : (63/20 : ℝ)≤p) (hU : p≤(127/40 : ℝ)) (X : Matrix3)
    (ordered : OrderedChart p (((⟨(74512619/65100000:ℚ),(256391473/108500000:ℚ),(877/1250:ℚ),(246134953621/1000000000000:ℚ),(42795567639/250000000000:ℚ)⟩ : ChartParameters)).k:ℝ) (((⟨(74512619/65100000:ℚ),(256391473/108500000:ℚ),(877/1250:ℚ),(246134953621/1000000000000:ℚ),(42795567639/250000000000:ℚ)⟩ : ChartParameters)).A:ℝ)
      (((⟨(74512619/65100000:ℚ),(256391473/108500000:ℚ),(877/1250:ℚ),(246134953621/1000000000000:ℚ),(42795567639/250000000000:ℚ)⟩ : ChartParameters)).d:ℝ) X (![![0,1,2],![0,2,1],![1,2,0]] : Fin 3 → Fin 3 → Fin 3) (![![true,true,true],![true,true,true],![true,true,false]] : Fin 3 → Fin 3 → Bool)) (failure : tripleDeficit p K X<0) (cut : SmallRowCutAt p K),
False) :=
  @HlawkaSchatten.MiddlePrimal.physical310Collision205S6Grouped4Support16Fast

#print axioms solution
