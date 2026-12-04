-- Prove2me | solution 1 for Hlawka310.collision_cases_Split37S2
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-12-03T17:12:42.391576+00:00
-- url     : https://prove2.me/submissions/ff3b2629-8369-4449-89d6-c663ea718d61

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

private def gridExponents310SharedP25D8N128 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10115100609891, 10115100609894), (10230621873470, 10230621873473), (10346562074530, 10346562074533),
  (10462919516934, 10462919516937), (10579692524237, 10579692524240), (10696879439305, 10696879439308), (10814478623951, 10814478623954),
  (10932488458581, 10932488458584), (11050907341846, 11050907341849), (11169733690306, 11169733690309), (11288965938099, 11288965938102),
  (11408602536622, 11408602536625), (11528641954220, 11528641954223), (11649082675876, 11649082675879), (11769923202923, 11769923202926),
  (11891162052746, 11891162052749), (12012797758504, 12012797758507), (12134828868853, 12134828868856), (12257253947678, 12257253947681),
  (12380071573829, 12380071573832), (12503280340867, 12503280340870), (12626878856810, 12626878856813), (12750865743894, 12750865743897),
  (12875239638332, 12875239638335), (12999999190078, 12999999190081), (13125143062605, 13125143062608), (13250669932680, 13250669932683),
  (13376578490144, 13376578490147), (13502867437707, 13502867437710), (13629535490730, 13629535490733), (13756581377033, 13756581377036),
  (13884003836689, 13884003836692), (14011801621832, 14011801621835), (14139973496469, 14139973496472), (14268518236292, 14268518236295),
  (14397434628498, 14397434628501), (14526721471610, 14526721471613), (14656377575305, 14656377575308), (14786401760241, 14786401760244),
  (14916792857893, 14916792857896), (15047549710390, 15047549710393), (15178671170351, 15178671170354), (15310156100736, 15310156100739),
  (15442003374686, 15442003374689), (15574211875377, 15574211875380), (15706780495871, 15706780495874), (15839708138975, 15839708138978),
  (15972993717095, 15972993717098), (16106636152103, 16106636152106), (16240634375199, 16240634375202), (16374987326779, 16374987326782),
  (16509693956304, 16509693956307), (16644753222172, 16644753222175), (16780164091596, 16780164091599), (16915925540478, 16915925540481),
  (17052036553289, 17052036553292), (17188496122955, 17188496122958), (17325303250736, 17325303250739), (17462456946115, 17462456946118),
  (17599956226686, 17599956226689), (17737800118048, 17737800118051), (17875987653691, 17875987653694), (18014517874897, 18014517874900),
  (18153389830635, 18153389830638), (18292602577457, 18292602577460), (18432155179402, 18432155179405), (18572046707896, 18572046707899),
  (18712276241657, 18712276241660), (18852842866601, 18852842866604), (18993745675749, 18993745675752), (19134983769136, 19134983769139),
  (19276556253721, 19276556253724), (19418462243303, 19418462243306), (19560700858429, 19560700858432), (19703271226314, 19703271226317),
  (19846172480757, 19846172480760), (19989403762056, 19989403762059), (20132964216934, 20132964216937), (20276852998454, 20276852998457),
  (20421069265943, 20421069265946), (20565612184919, 20565612184922), (20710480927011, 20710480927014), (20855674669890, 20855674669893),
  (21001192597192, 21001192597195), (21147033898451, 21147033898454), (21293197769026, 21293197769029), (21439683410033, 21439683410036),
  (21586490028278, 21586490028281), (21733616836189, 21733616836192), (21881063051749, 21881063051752), (22028827898437, 22028827898440),
  (22176910605158, 22176910605161), (22325310406184, 22325310406187), (22474026541092, 22474026541095), (22623058254704, 22623058254707),
  (22772404797026, 22772404797029), (22922065423191, 22922065423194), (23072039393399, 23072039393402), (23222325972863, 23222325972866),
  (23372924431751, 23372924431754), (23523834045134, 23523834045137), (23675054092926, 23675054092929), (23826583859836, 23826583859839),
  (23978422635315, 23978422635318), (24130569713501, 24130569713504), (24283024393171, 24283024393174), (24435785977690, 24435785977693),
  (24588853774960, 24588853774963), (24742227097374, 24742227097377), (24895905261766, 24895905261769), (25049887589365, 25049887589368),
  (25204173405748, 25204173405751), (25358762040794, 25358762040797), (25513652828638, 25513652828641), (25668845107628, 25668845107631),
  (25824338220281, 25824338220284), (25980131513238, 25980131513241), (26136224337224, 26136224337227), (26292616047002, 26292616047005),
  (26449306001338, 26449306001341), (26606293562952, 26606293562955), (26763578098485, 26763578098488), (26921158978455, 26921158978458),
  (27079035577221, 27079035577224), (27237207272939, 27237207272942), (27395673447532, 27395673447535), (27554433486645, 27554433486648),
  (27713486779612, 27713486779615)
]

private def supportGrid310SharedP25D8N128 : PowerGrid 128 := ⟨fun i => gridExponents310SharedP25D8N128[i.val]!⟩

private theorem supportGridValid310SharedP25D8N128 : supportGrid310SharedP25D8N128.Valid (25/17:ℚ) (25/17:ℚ) := by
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

private def supportWords : Array ℕ := #[674493019768608314834822858774342384040736829568391210101987874471626609952595298157167416856022598140946482787050606488367254602054032898453629229404009448623281846028527426459175182038368045043739923589672701100681320287735221172100543750548467674413608677208066486041236805150661857537228446718688677515916132541670433650755867605451316170787035319266896819684829412302667797326668576431375988275368332725983876,
  76213004842636254154772565810726869129043896778499521115225421254075356356075768672253565200893778699487766578606289657774053670598067344867877912184330110679520054373068207976045080548116095393451594979178611416552441851094385104064974837870512137400732732076528753117356732443947794299040796397254800294718380199805322683213980405767442063319610844315298762518609496017181240314392697448222471423451448228233915,
  71016108904033543533140084201072011632395363852260620725890049561392535799661121257715974263187966157322394026854494829523106596576943647009786836330190813776704347863987621560444253108642528306052200834882507116505257313560229457244943026354087531229546168232909072713028707439897039993095236707635743476044402064751231052878824487203489998800544535664224563193392122476514639441957839108629461761808763119923356,
  96245436953511809349633451765042256689162221384367807834134400685182059291019942041612238578308514781980855635713777100105807869823396713914289745335499391420667867576898587449588210233371585897450537464676465838650242712352404248113125492267812422406215963316426454281979452318783441250693808899652866196957938202864655106860082969171869606091063259611280076795321936134991395343996041751020127602899135212142321,
  691660138068408591384378872515270007671274903863448493116436916987908317186225867959518025381993064420631990268938985999303663711980911925454985301039495876063147651165989413520389018425804986807372455159480065949375930006086860985260191257419175319581445939198026347453645239075236092436083872864991486779307357239984351233112398715055753191644813681315767550726815454024611828941510650889826098100854312742007673,
  618991274101501120965148598850582364172168453908478114545426823597998059339248756783222942661857423990816629089539432575457459400330409612985463706148847400321066932423458329097107314451817792158424614133205032095871485362447757097308992648723717150575871871571009726749384822621304298857040783267619071389281810644027854817115382777087397734282372517593418533539160586857189015533152552207521820055605013080889243,
  208211773268885180654886065864845439006371973771998479133563615662823466944632587843874219219808007045873479670857567050286796543664497258426499177256867604721701731257806802744672055728723962889097077618572666375870031588372085577292120664784857681058225038103148642977913773411563511822763559721550187329230610970056692082442561816676052584185598843862921733845004736985333753174308764779764551279690283047186344,
  614379983986313175817204307759354585911493563806526370278249002533930734464050779134780156309690847876815198500838471412780513908052418209460564851493125132743570507236989312546759743249322941966837613199141872319231913411317712412288313033786788825229968173345464280354154751870361057425084423606593955981471051223419562239623684064059771649855631758812761261832696771574088326955165039551699064663798124283454972,
  618656906575094701835551205293996201958350016364822913228207539534048837749682611932572270961735576656539445597884219753593723663774172055475206683577513169245662638740009617172003434714860936037818614598878084599939474252834473634222886002015201255711939792967895668800303933475103488116888764428589977043051927094557276510872899997175824300162241664327598146570459322159715397563234332143604677654882535199267507,
  105603045201327978325211774650806513098714415586119456686420184235675523926065513646386491788875419109198799666574308252918811333150717095463007250156683567726866814646559167934331747014292315609454186515918257136581553290288656482847340050781300741458637540657039003286279118734507079399677123101581598532733570312197542765902468305598126625297266469459737274748395270236651466994944473690593880897215212710743742,
  716091390785229253784610131094051970437711556542197161523851881543982381434182334375009451687591513323780710187820696180862939151537700882543740642927751873838729454092668494870733897332037499703969771158331784140845850770644236957872119440888427490847374562058229210221997573999012482654323452901182380115639935517333070708717905509053590290283021134710324099864016282453207666423781671950096745287310524086971938,
  27600144670203079633740266691128563853620453296246686957433663059463002220459413206367204174730749074129808201948559997724129492504556745756741794346844470195005686509977824125252153219210945266884435421817394593331822588341619613910428660609360189229046984146069617917118323545184650129359705997236769903563178226168368988932631478964359313461148684861079077372052098022283580726175397182609920437809460620773262,
  7826051248576280561315231825781469738602370575587619778356998022532734519809196325586585128792744159313271180266202707238291856528118287469468479331834074193080756771138918659545144579717366875191646586558175803014217059921003198932886609261645408857279768973731763935403195040182893364884733981506854352369257099183384501001191459838719670748380148465199538978911086496526813786109285313523975114665318647309770,
  759035828385242324348846204922797184095727509350809673582720549709423548224332378093652313464253280754963406579405212450587298553521228569611132447285684715723638947760335303367381862846233207868758870773336236772801062829235604600350627334448651809104290148985626737644128979973764744305898291358717333928642567880602742199957220231107468539865674941471838984188257388129906152419145392738005417863255654675349308,
  625956711826308747765909952099504466804194332741206679549672134233617049552904442924579626664100672006280383728463019898900764352348601906356799555653960663835914397622298293577283652344878975782009788555012843957387464034461767557392423163914978441373789384535298668177875354984084905826496544382975262100145639286538415211823742550024284825535424356283937891975388335010942430021411680278563575359884654215236984,
  661495960062840864920999941426621308489725801276624710025342702098793184480968998185151488950392947094110283428541327498500103190026189956508722030711258549092589175304027774614707921648041090486525515134486379694786397891878162325417801400154903415182267590046231586023880953029139505689774128581134311985410049861913411008535010993106448510212439402499452029837210971277268332764138053873737455880407291771490994,
  106416870373975449999144111399099397229595758968140378521086611648023844594736218086979174771519511367696188347051714803488121136137241271340006787292067275722699815558596257783489326590545407473494548415400431983370419460624490639145606089341788261663077101098953080366947845131063005028830234056122141334396922018643218399058007837129538845044796322379164812081618227507410796027043605009685056295065381356001946,
  51079114934746407865311292881162036661506856641986151738075060751456344622869030499865777942593776034534216187066304251355107522398346589660457448288323660022543865436763502910356026329679311933112468084839334911565016517296439877077233096305421787979382474642854576934011648666330820767045500005119229392420034099938265144518748242646200465888839424502910806386421520565158094900671418772340596083750583239116051,
  652052056563295364625074680704044754758056789100332519473818105331936538828917636037864870412051495751826261555080041980881740318532953155956539239128412502036592907773145264271220408741034327411080056271652955536769099304464885325415047698394311158709556705179266948277048385702906759062930869000202798834690759035347344195780564769675372902138057173143791573276254489311997367312952175855669940975092270361631094,
  613923361726259352388871846172722841112462127377871546672882700587205604286275424535647800490119381606042123219507189319613891255399325988006068980872597032545764952582226584221182489591726372707654896700492145827439773668108753291900895035172084938321859733886301596927387356298185080495522193639532036046762304573321541758314379333831432410894098079723631252870119833082617860279791596444730687115330729628766115,
  237681504078416547704674823687806994300294802478211410861008433520719787902894074687555643343012063514601708264557907953666072761722472741906495594500769376728003612728546130864514367892693918233220480873512489898375091649138998995725554164894045257957815456801223521713766521863653169185803869592481224435278287048908500294006097253049455846986370825194309988298880790272564113893898809476432291552819027253206606,
  12693708385885136823236739549593951864745751324748918091642121380321659304171450648011411143425148076457757621381629714660861849860122995893040468311513005278685199583148684623127866446786627234545551537477688116889956062240859959758558071131039976881525335216251491792975955191258285317872702345061287988229054085054427380338278922653314516507762233236631275229344598182417951112436737563047605327731179525839726,
  25349845552279746778495233202101872468374603346324969812875686783790964873947318712733444243268137219932969551148561649134346472893043511886464117913728349433800228077944400695829989767495829612117235503686620331934920317374167813178948709756137063655486415872560234270635810700574650924079778341155859810966147323747160829493731618019939519237604634487243947476335548806260912006999854914146438642068302700309316,
  659718546096879464427820673955900910516058281336071764013393754909379180270389345915622122660050586614037424062693512223072004244070497821563700852388489229680721908293231886236653877662257692092943238206376704220600238925402293335409354004175445833223211018125967148418481667979198317698973752721248766364879609783320981729113889897300322852281614008105186507593228829929241257554210454486179186565341190412205084,
  654704876880432547497209737786201390343503540595131805980840456320443113588260918076975398680290969342456669925836883926400389919488964090283971412280472206348423998792274585055103937075957219147631591297592290592749871738206551072019037121577791684310455103844404864082550090639110546162076105367421461856847540989374601927927534736024333486000914731347563124206499820908969887805659959890188377659876498360408946,
  246154237500334023241676747722444817706558027907152218985192404054863315194878890731383384905398489184664431905330438650700517161430507125671312597890887919817656084645837012200318842211849277325768475363796893330429988334442797189420935460386996554062197760997948228249244939794734854144304523712331677681630181933159637261778581739547403000425664429601883363755966473107731815356967297747204059026165410952845554,
  43495369261904704234187703705838129535427661591508416635190906361997339552711720420095696414671883382850271667013988971382692854450163872843106126725767170464339517241930379218753779873382384960388110875037153778613047460735031666390956297883851380314091147126010395369534987159280286318720492193194901262452420642499100933379225008476553287463983535389735352877037680708829747014707464047945910994557528596519790,
  136891752673006167697082335349026404290137953060433242965788627148942525240055925901975669347480779335291828761429430077518918355624321185878454307869958267841529221325407618432680892575975555983156274072353694157233834023030076987347287894886707424213872656053941062410628983660531346733212608709965006177204273272286158422230340395250307496572184135158304078898983754569207961223117871813447795648178237402054694,
  97754705829074623835781222075476781477073761893483178925721412541845045153362341989567377488712326244301475685419268211171023086987135592909232211678361692436483993762693291909917583032011869304444063220758427730306857385788490354847752623924314640132332317418321135782580538107483978706478977789385697404130464192594202232770316477747506766706706798936982354397770515982955024770593047636802863207773301570884620,
  701268479671423663771138165262050913137189637406797606939419519165663434720581006920767737716492787986693047057013518294633630727947263611069336000931148287266813580930296504662051367379305641382568527333503913706929658725053149967104046417740229245972596512213335050995985409305514388870987685159801884303657312709353908032121829317602170298816599242819400647200582536362388450073309965686991265549119580505843767,
  890519135103408370669720095986429560041941336430492093953702520832434773055716122061084263346626361214602907932454308461595280742835786795055898658579065462129149985769049514037627451267559626099948972198515978368086615631223884067794536211508073206453348219621202377051362376997910690381879739632070476176829503622105105398621568188340940318391431427742425677654482344976778092182949257176629602933436856818328274,
  144182464931404370650469176429348037988114867740618007637661094986344957347045991570458915781977833663890611769589108806171419991378588318129916912265805298781061846233652849235770844228648177617310274246572212184329494608658237264900101271711147331628906765853566616863461779391852976385121184934523195995065668865989977907861225030288946417269026671265103333607302088142795991665618202340330581862776571186490398,
  20070589482439076465575473138896210013684600029190710325445751720336938885232618657663405145420564909778170664762751619639253961799463983527504156956506407579720654254942105704508690921803836543230781899278801830935717031790157270147439785767919005526876519197152859206736178636196816446211497026849967376172374]

private def model : ClippedChartReplay 128 524 41 4 where
  core := ⟨⟨(291254637/257300000:ℚ),(3084356037/1286500000:ℚ),(877/1250:ℚ),(2494430466437/10000000000000:ℚ),(43460567843/250000000000:ℚ)⟩,![![0,1,2],![0,1,2],![2,1,0]],![![true,true,true],![true,true,true],![true,true,false]],
    (fun j => decodeChartSupport supportGrid310SharedP25D8N128 (by decide) (25/17:ℚ) supportWords[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(89444809603/1250000000000:ℚ),(19392789/1220703125:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(42758141459/2500000000000:ℚ),(42376987063/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(89444809603/1250000000000:ℚ),(166710289041/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(42758141459/2500000000000:ℚ),(42376987063/2500000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(9479070440551/10000000000000:ℚ),(563687700909/2500000000000:ℚ),(42376987063/2500000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(9727737044507/10000000000000:ℚ),(315021096953/2500000000000:ℚ),(166710289041/2500000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(9733058154889/10000000000000:ℚ),(156180270881/1250000000000:ℚ),(19392789/1220703125:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(9479070440551/10000000000000:ℚ),(156180270881/1250000000000:ℚ),(29370414621/250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8221128010389/10000000000000:ℚ),(267081403503/625000000000:ℚ),(166710289041/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(7149546452833/10000000000000:ℚ),(2030890717169/5000000000000:ℚ),(1510762646493/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(1749400823731/2000000000000:ℚ),(805387559879/2500000000000:ℚ),(166710289041/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(89444809603/1250000000000:ℚ),(166710289041/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(7169375793857/10000000000000:ℚ),(266252733629/500000000000:ℚ),(286585969433/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8432649032099/10000000000000:ℚ),(2030890717169/5000000000000:ℚ),(227660067227/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(7149546452833/10000000000000:ℚ),(2030890717169/5000000000000:ℚ),(1510762646493/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(1749400823731/2000000000000:ℚ),(805387559879/2500000000000:ℚ),(19392789/1220703125:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(4443753972301/5000000000000:ℚ),(75855295123/250000000000:ℚ),(286585969433/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(8668789847433/10000000000000:ℚ),(75855295123/250000000000:ℚ),(252652033301/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(7169375793857/10000000000000:ℚ),(266252733629/500000000000:ℚ),(8483484033/625000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(8504581395797/10000000000000:ℚ),(799605064139/2500000000000:ℚ),(29370414621/250000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(6972143138451/10000000000000:ℚ),(82756365889/156250000000:ℚ),(252652033301/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(1807740894969/2500000000000:ℚ),(1272337765939/2500000000000:ℚ),(25110993127/312500000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(7405079402681/10000000000000:ℚ),(1272337765939/2500000000000:ℚ),(227660067227/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(7149546452833/10000000000000:ℚ),(160411639279/250000000000:ℚ),(166710289041/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(8221128010389/10000000000000:ℚ),(267081403503/625000000000:ℚ),(43460567843/250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(2138239963299/2000000000000:ℚ),(0:ℚ),(0:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(189455724851/250000000000:ℚ),(2030890717169/5000000000000:ℚ),(541040052643/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(70114812847/80000000000:ℚ),(799605064139/2500000000000:ℚ),(8483484033/625000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(7198023049541/10000000000000:ℚ),(82756365889/156250000000:ℚ),(26772122211/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(3/4:ℚ),(1:ℚ)⟩,⟨(5760797527981/10000000000000:ℚ),(574145659597/1250000000000:ℚ),(19394451877/50000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(8247016629711/10000000000000:ℚ),(2123706918363/5000000000000:ℚ),(26772122211/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(7843920915259/10000000000000:ℚ),(75855295123/250000000000:ℚ),(166271624847/625000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(1575641617783/2500000000000:ℚ),(1272337765939/2500000000000:ℚ),(166271624847/625000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(3523422575801/5000000000000:ℚ),(574145659597/1250000000000:ℚ),(541040052643/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(4129266604647/5000000000000:ℚ),(2030890717169/5000000000000:ℚ),(25110993127/312500000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(7843920915259/10000000000000:ℚ),(574145659597/1250000000000:ℚ),(8604629107/78125000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(498755287857/625000000000:ℚ),(2123706918363/5000000000000:ℚ),(29370414621/250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(8221128010389/10000000000000:ℚ),(267081403503/625000000000:ℚ),(19392789/1220703125:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(623607616609/2500000000000:ℚ),(43460567843/250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(7843920915259/10000000000000:ℚ),(75855295123/250000000000:ℚ),(166271624847/625000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(1224395364683/2000000000000:ℚ),(1272337765939/2500000000000:ℚ),(1510762646493/5000000000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(133686722763/10000000000000:ℚ),(133686722763/10000000000000:ℚ)⟩,⟨(133686722763/10000000000000:ℚ),(133686722763/10000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(133686722763/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(133686722763/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(133686722763/10000000000000:ℚ),(133686722763/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(133686722763/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(133686722763/10000000000000:ℚ),(133686722763/10000000000000:ℚ)⟩,⟨(133686722763/10000000000000:ℚ),(133686722763/10000000000000:ℚ)⟩,⟨(133686722763/10000000000000:ℚ),(133686722763/10000000000000:ℚ)⟩],![⟨(133686722763/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(133686722763/10000000000000:ℚ),(133686722763/10000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩],![⟨(133686722763/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(133686722763/10000000000000:ℚ),(133686722763/10000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩],![⟨(133686722763/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(133686722763/10000000000000:ℚ),(133686722763/10000000000000:ℚ)⟩,⟨(133686722763/10000000000000:ℚ),(133686722763/10000000000000:ℚ)⟩,⟨(133686722763/10000000000000:ℚ),(133686722763/10000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(133686722763/10000000000000:ℚ)⟩],![⟨(133686722763/10000000000000:ℚ),(133686722763/10000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(133686722763/10000000000000:ℚ)⟩,⟨(133686722763/10000000000000:ℚ),(133686722763/10000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩],![⟨(578114873453/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩],![⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(578114873453/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(816879839719/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(816879839719/2000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(816879839719/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(816879839719/2000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩],![⟨(578114873453/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩],![⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(578114873453/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(816879839719/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(133686722763/10000000000000:ℚ)⟩,⟨(816879839719/2000000000000:ℚ),(133686722763/10000000000000:ℚ)⟩],![⟨(578114873453/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(816879839719/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(816879839719/2000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩],![⟨(578114873453/5000000000000:ℚ),(133686722763/10000000000000:ℚ)⟩,⟨(816879839719/2000000000000:ℚ),(133686722763/10000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(816879839719/2000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩],![⟨(816879839719/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(816879839719/2000000000000:ℚ),(133686722763/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(133686722763/10000000000000:ℚ)⟩],![⟨(578114873453/5000000000000:ℚ),(133686722763/10000000000000:ℚ)⟩,⟨(816879839719/2000000000000:ℚ),(133686722763/10000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(816879839719/2000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩],![⟨(816879839719/2000000000000:ℚ),(133686722763/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(133686722763/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(816879839719/2000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩],![⟨(816879839719/2000000000000:ℚ),(133686722763/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(133686722763/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(816879839719/2000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩],![⟨(816879839719/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(816879839719/2000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩],![⟨(578114873453/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(578114873453/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(816879839719/2000000000000:ℚ),(816879839719/2000000000000:ℚ)⟩,⟨(816879839719/2000000000000:ℚ),(816879839719/2000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(816879839719/2000000000000:ℚ)⟩],![⟨(578114873453/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(816879839719/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(133686722763/10000000000000:ℚ)⟩,⟨(816879839719/2000000000000:ℚ),(133686722763/10000000000000:ℚ)⟩],![⟨(816879839719/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(816879839719/2000000000000:ℚ),(133686722763/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(133686722763/10000000000000:ℚ)⟩],![⟨(816879839719/2000000000000:ℚ),(816879839719/2000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(816879839719/2000000000000:ℚ)⟩,⟨(816879839719/2000000000000:ℚ),(816879839719/2000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(578114873453/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(133686722763/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(133686722763/10000000000000:ℚ)⟩],![⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(816879839719/2000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(816879839719/2000000000000:ℚ),(816879839719/2000000000000:ℚ)⟩,⟨(816879839719/2000000000000:ℚ),(816879839719/2000000000000:ℚ)⟩,⟨(816879839719/2000000000000:ℚ),(816879839719/2000000000000:ℚ)⟩],![⟨(816879839719/2000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(816879839719/2000000000000:ℚ),(816879839719/2000000000000:ℚ)⟩,⟨(816879839719/2000000000000:ℚ),(816879839719/2000000000000:ℚ)⟩,⟨(816879839719/2000000000000:ℚ),(816879839719/2000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(816879839719/2000000000000:ℚ)⟩],![⟨(816879839719/2000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(816879839719/2000000000000:ℚ),(816879839719/2000000000000:ℚ)⟩,⟨(816879839719/2000000000000:ℚ),(816879839719/2000000000000:ℚ)⟩,⟨(816879839719/2000000000000:ℚ),(816879839719/2000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(816879839719/2000000000000:ℚ)⟩],![⟨(578114873453/5000000000000:ℚ),(133686722763/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(133686722763/10000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩],![⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(816879839719/2000000000000:ℚ),(816879839719/2000000000000:ℚ)⟩,⟨(816879839719/2000000000000:ℚ),(816879839719/2000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(816879839719/2000000000000:ℚ)⟩],![⟨(578114873453/5000000000000:ℚ),(133686722763/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(133686722763/10000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩],![⟨(578114873453/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(133686722763/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(133686722763/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(816879839719/2000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(578114873453/5000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(816879839719/2000000000000:ℚ),(816879839719/2000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(816879839719/2000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(578114873453/5000000000000:ℚ)⟩,⟨(816879839719/2000000000000:ℚ),(816879839719/2000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩]]
  bank := ![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)]

private def tree : ClippedChartTree 524 41 4 :=
  .split 1 true
  (.split 0 true
  (.split 0 false
  (.split 1 false
  (.split 2 true
  (.split 2 false
  (.split 0 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1154604467822226071601351575437251593020269908197850555219614575908991044029938207274217071276346492504174609986041174081864906373244620060633938448956455596103609294666705952373682801385398310453956024626008118804754358718666034316477934124052610 (-484219875410274585651861/128650000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2064810369426546211550845864692459304901162627132136588854429416324564469154767003458995863030231323809443209436688546082814717887969382726865570623043178215458838228741029244959447929666130994640702273996131064868244866194919745360352922099171457 (-4822913824280619425870757/1286500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 167025166774865864474646156271264187047429237820192164521267056188042642911720616901011693926725919447029212984099208579118255384891606201082209045274406884003511913352139157498280091210226308395022356160553786768332135459455453566582544462553217 (-607910640835698564700563/160812500000000000000000:ℚ) true))))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2131710454043904684918249279456734847002000914152736334533146661751010899955329465864789998779447543624440674986438874716486936948609788435595390071273456683632652629339416448704192053897673322565689006921732405990371845233839429400445535408509191 (-14970390276834107724939/4020312500000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 109593714746060115993019059747991674202367442675990764680344940595523916019710192794519572224052980362561260412059500476081718770119073781970937931427823158075474196454154979201266260886039545450802021981275312020306901142177965414343297127157889 (-2436735274075985615860149/643250000000000000000000:ℚ) true))))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 212295514918530108944918475308260019620046032773384146938247409983024707332909953228891021445121710580818945655808256375486890408965535969939585432917786319435155896992303709566041289170109066202527830000748297043778419831100040316127034826707201 (-2428795733165439544663623/643250000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 618659734241604459481051784665154366655383930833029214413595565602509867688765075474505666929401777831122450248995364892396811660557058019763383630623326018582169542164653802084583266167251543162349013561367241575270719390524466652304210533437701 (-962584738822448400505119/257300000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 12 1819052008509190359354488928388614773301267628998301963486802607640922751222362192022501027876264734065778937772019506252083111179384095823493825995291565148994184014173742731570364676 (-4870326921224922340999371/1286500000000000000000000:ℚ) true)))))
  (.leaf (decodeClippedLeaf 12 6381973766473357644755584373024008241464113015084142092356776722474819492816850597414330601404839955010004695946911634778573065049343658245099049455859425221411646966574027234667811074 (-4871654856760728686140149/1286500000000000000000000:ℚ) true)))
  (.split 2 false
  (.split 1 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3212300976772907667646041467792215378946477354666145542894092100159085027843644184773095104524061099214364982022224517073318718147874282490227048933334119381973884301652283541422706298664673268679857982302898449749966640161402097796624015646474369 (-4759822211208358131426243/1286500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2726343951077899907081211639342844059924181568969969083270676146012638657339680014062707216496806507004017784889666132486500106832209030639324941390236028006779920257623522135014543163448286410900901065695841612975561175660710396390492979081400581 (-1219500280862364279042231/321625000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3174589343927539690856103375747081606636868600867079446716370022622779541691877464776315463261924639384333211019426621793222874074173733367056031150699484307642099063235169894698542463972707974460171567705537545455828317827197370140667147861450881 (-4815166704276971824089147/1286500000000000000000000:ℚ) true)))
  (.split 2 true
  (.split 1 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2418791865523760197245205963857782458446268133647013089923141173699851230878874788822065971780233508668816579509461911232384322282017614892271878530045482675591951536533083206249934976794201266872996000617617094611462790373205509484760654044274817 (-119459937045401496061281/32162500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1181947754975367759451827941858075242334537698053565150019861769533826800629284816808804046048853154054100655521751677180612544954135978490217101991032551061734575238951640194448059193508155295590994875505123906991393204573210399381687644618694916 (-975622945600217152385271/257300000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2511674910256089579437159306211256116740025722091133636824513983470516547022664730167491086507070186683116199444840154931445128932879081093206165808369044900236378081194560605081722775146216309676406548553527216469465656600985862483306737554993281 (-4847040149603746577851971/1286500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1810668272024901739244741349568815548013164263474853294342362374441896451741839971311810407787708621460259488549521584979724723698735363634539963409547072473924326987567895244971574591747638506330325998440391015729790711507921550371769082189861122 (-304726540012114565118681/80406250000000000000000:ℚ) true)))))
  (.split 1 false
  (.split 2 false
  (.split 0 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3214539267727050541857720937052320983258541868643871402997834297237513879878673424496050422911256048550908735578908615332324915777204819944997807342053381794965257985237031841949203520220924828307449860272854154689481853947909952066749900499665024 (-952627752788621180517231/257300000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2802859182272813718644437660566798020159402235920823186350996519706533765698829218678178636344126216439154206836445953826350521293425399076061857356197874313613459100936588034574144178254542858947322222936445819945185819980521692233096124073660682 (-78674001800923845660231/20750000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3223510872771039171205156879828646898574812205957593935822518464514120643906339769145119590634179248534711143623765859389567173612560173660364229079925714626619566293561550168257740390805727418356510352620931892803239157429334284204874290673111308 (-4826037981356564454943473/1286500000000000000000000:ℚ) true)))
  (.split 2 true
  (.split 0 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2853754938280142577236106783767425931108870538597107975006117431860783630911942881851965689436039488650020524606060657445402047914967540008406908019236524111978136263678245359499997845682023004150593111256525304996229914523450486086836434493415552 (-154072317421020256594227/41500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1188707142043522889156792917320118371324830942904819160645630892871252658025530384421022998965267302049535497917262139520754217910657272465622784847313058302423264092364316662653541623134751415337559218314087464147027290487896448348179584601342218 (-1219530959660896938141207/321625000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2880123419026446127775881746531849221275142566515442494683115069722614702054405874428282815299630281568744651928137691234734202838416171623334931207309024941444406047573651242909780489231091826246386471202461611752018558372086461656250580273123458 (-606436579743894023038353/160812500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2179867166841339315568577641088297912535843826767876026144581382333460561327261252235175830287302922145826938760838693414580440654766919023598850897060355198918268693140378440946851307376087035431039980665983102560564658352932967472103815838191746 (-2437728566168686503479079/643250000000000000000000:ℚ) true))))
  (.split 0 false
  (.split 2 true
  (.split 2 false
  (.split 1 false
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 181854179700305702077531223577629333304598104778330645423035476127419522465414627653201212140054813942742117329528401897240810047919080779083515844437747346127845263914942146121099048360472175278820198106105859437980942780881703020394827011289359 (-4866033553972209434655567/1286500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 92874319728897672846980704775641377646714818409446625538435694937929837488223647016138282275029206400685618764264831277586357998629359912629448465783973830644645369779874549254763052990564516807407534050314294965948945705771433355681505850503299 (-2436429807976731606248169/643250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2955363418508002911358672583702378990669117123510400784772920379729734595284736549369683871331547010908286762259553329035426944945983265257164566217397477276735535572830014233474931991242494763413490069963238337345582460234837843224135605619151120 (-4877245742717189519872563/1286500000000000000000000:ℚ) true)))
  (.split 1 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 296438980671590571667520010790333635816875847476943219686799496064665350850366525407917655074407767674753307884394972915475547469548610842592378328019920129267000644133791775157979032930323671906738880675782003050131635249782556029319769357066368 (-4853812918788484923554661/1286500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1306458885213386042675269323059201293866988513759128808326367120262773428401914177289076550613028235072055114382150896360827084243265736714146436468683519627851311084185981182690507996113691828816099471768883959047476877962211510600306931130835210 (-4872578967254705878367817/1286500000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 663206889335547522038018333573073724810385109644785775188861678379805753994005973040342014756462882473874641732260458543930115453526214181667511971098263431224995305497421433080225322883441656324116331333395915835425963856277723133981053350334730 (-4863767515405914326600259/1286500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1120612987950983293318201238143843286673152355194104637111022553072599300189647350842142037184032723118081546470978046527806351156429360934837293805935486524968507695264992689773441822151368925435074552791010668088186212197852875314190010495684880 (-4873206866773697168403951/1286500000000000000000000:ℚ) true)))))
  (.leaf (decodeClippedLeaf 16 1105265146199415662718872748608192080230241481508704725782659409534315354765857948703650683356198274536587844687028082214075540829712681969675888159862881859909811900733072580052475518402099511062453963827381224967000767747485858977572800142659850 (-78175568658304370476347/20750000000000000000000:ℚ) true)))
  (.split 2 true
  (.split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2950169920860456266713673680689165256160113435643854286533798342058229658651369003597588658349414163931055386768505147502753464026869669456191887784229697052462465678835751039263367110478357293731819942366662628113386897870905356746845741081579788 (-1219344692005891198740351/321625000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 12 1733213213055232093169524094865201176993369559107321535496716067094342536386121023054242918227842497028366321000424655383371643886494058643896913214899892752222969806657408317753049356 (-243814064080237455677307/64325000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1449802493823572652390686374913636419247587168572502570798439705821303339161587681810660220107657897369332124272952014366596366143862420148903644866021022593331375614742917361626695402896358139364554444347717824981534123253966559186971317179101452 (-487773025508537599823751/128650000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 12 8359965832824177920263537256182963657674510966928891674466469566828317627779041076415020856292577360735503716089760592246006992001772937758493862507206400384708154165672581367225471244 (-965623366108159740348543/257300000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 957652211113920114446750327612392530584668536483156476902465807975786080953037767569181917867762211079560157734292908815504150872528930791670500179667156406692830316635754008725741092126215435881983783113298107932573187404521511362941966189596801 (-4860404929842086943655557/1286500000000000000000000:ℚ) true))))))
  (.split 1 false
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3010710438806317943399385987095123789654752675132956099820679129896154329238281482805750519731903254110093791877663054414615212512893737525459292283581047117949934203532512869945163745062878468596636301346559160405454650509994309562149967744618761 (-971615679239943305852031/257300000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1594860303081637591101290369753050560978483587672176293147468647741927558874897382505693173181932048666918404525070688679624568777922095714598572543675081315172744219036230188061148338282677833664478775551683079176317417297554074330262518900871433 (-4830094349604576196769211/1286500000000000000000000:ℚ) true)))
  (.split 2 true
  (.split 0 false
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2193563008017161012010521602946481553414222381674798962219635602846435964393269194301074381623367950196469205280962699896829881284340967493759837674580610586376787344322624279215174534262522881278395337009967186511833149340183744895137934237114498 (-2439017767763942658333567/643250000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 766179812016735758667978140629493480431632783941025494845120282351843422975977216595824922576557726136612883463160599272063976855001928765849461473653208870276125805654107710514048424748601707568178628391226266504365673390522094921391098044326018 (-482879391048210983650677/128650000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2385508601716696898316981219109093850539301751802728376693463976205481773274504021451243819056355326702526367013351523942670780423680584639630105449513132481639994916015522801837908334993379262604059394092321286767009383014668706930883569862701186 (-2406803584224448135207023/643250000000000000000000:ℚ) true))))
  (.split 2 false
  (.split 1 true
  (.split 0 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1136861949340518752913227377643290423102204651780217182165786896243185781551034523178953518445318830808371546740004858728749178088950575198907145641285093556087599062562473596952251267067258059458171252046542056799965886023577900296510776924852506 (-243565453107136583989857/64325000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 946308043184532804088076839398748315043287173448461235633348266945644555822089134629239681935667326891878682035079980013541723114787441897755722552020778720640332360352377707451946972677302409910179442642697554069722514521497132480364377615761538 (-4873842460963562517403173/1286500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2063497369662691250191539764214342290318013145861362612976344911206605019765697904896587636001333976813564575524812049981435070382418650365191655524300759314857991231153643065980108365899791118834069138029410763378881410666508639797062314351427869 (-4871669730500214216037563/1286500000000000000000000:ℚ) true)))
  (.split 0 true
  (.split 1 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 649390190398130178404796137165469839182864962091908557778853602215903866376840451633835595697408426325306900342229595512962540955696575569735436945597683955446809728286290124435937652704775108158398592837261722090876214818566483924565100892934431 (-4841661774304451956466211/1286500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1889373685491702843122867396925880177784607936639743303512747055072448232909482500260039078387575460121946359866342222669198241471851784468258885555122255213712637639832882366259406962643659386444181246571017091517540668853098058502530132300550432 (-120837516902856578978793/32162500000000000000000:ℚ) true)))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2277330147705665028549969923752086667378240549843554143538276282782810511438115218248026015701504227233076038986167654855766138308591379110573327448228940354244544700621786814160367978659981040496566775365217155202940017158464705078077543436669215 (-37740927864472974893547/10050781250000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 514957992373515959653317501490211609373011799762177952890883993200839211097012334983076299061053808028278140471554257149094833791197460758540369525552199035254032686448594087585675695294639921257290301307357922504337451412473361763104579813003553 (-303687275608040683630617/80406250000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 1743619771992549209540222263276543776627654308228273699605626448419395550007142344926146049755422247455562965718385373304063878334620648763143009547067735075229987096681519574076628343177219633842141879153476334072320552529330046914283270849802370 (-4878008350942587112415373/1286500000000000000000000:ℚ) true))))
  (.split 1 true
  (.split 0 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1534511829160829227401541471139549040472527951064680952263244440883877738110388428004741540532537810269496001119821771330440112651741082528083488254479874618333128365192387165773735069189769269038034213577888790735489761688893368285553860578005274 (-485213631253715669950071/128650000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1054435757773239640077084352803947373333519280895195909152094415383781037422081785359609475811902549476132018846772550116251909397332499474378724910327419380395383406801987264632813033039872661902305369486356290869578519248225623924643372026253442 (-194769783032188887268731/51460000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2807739699992916879352591413810758951427553318992411380178279682443748298069802718435628696984360059127773747655660949939417581897947864743848001424753491322221868026610685052442990711409808670499171359045374194658821823229910490634063883362259229 (-156892289614836995679501/41500000000000000000000:ℚ) true)))
  (.split 0 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1948540436182802778677322948527128736136420631944491565017325889844059610262862420806704038022514998860234435538670568253221656466605053572653919996340339373846563860260595142391764196860823263346074441517863927714144629471984633812838850414166298 (-1217437104194503105400709/321625000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1230301512808679945784010515135362214911444958783432969218686087976728815220076571514894425239496767112452723601109897138163587839378501435062772424497315668407726228480435195310914988877073980668568550345147354744549547209841174759757142080508186 (-974527444668327492397257/257300000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1678729885351253701376745852830825192712269072864520980946849051401318143460833327809281264875544202133897694686262132961004524402567209834430068175684209667771942341823046605387349430379687274634568844614365955542848614703077659780869303452979485 (-157024953835550028027201/41500000000000000000000:ℚ) true))))))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 1169514903455155547783096594526214565709476119520108697160937533141055316374061281857712381911831655965411566888549205440107092044314298771378152096735064003282180936992636952785209321951470837671086983383849568000073601316755398816088551630811266 (-303183642102953840002053/80406250000000000000000:ℚ) true))
  (.split 1 true
  (.split 0 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1485383279306733634656562539540559889817644764402799601963332694294920638051062022236862512730672985516050986473416689657182369913554153712493254018125806785145643993994278824646232703762037936150934810155581080184895271846219169606080648951255322 (-2405937641346777983449869/643250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 837394570816932026220559850990709153538516627309944385958376764669257436872100446812356614421970497615704987344051039072653600248537445835693601715945029901204839707138594559256114942378424365745121617325766375313423383720345606663374183222227226 (-1214439177431208390285141/321625000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1275194258588152151017699272938635347581448647841912846946322962733976074522630463569927492017699559238515679620597252957004638135073871223795774708153277572381170330701362365796097682822199443364485093215253209668388150604884160062490100599394433 (-607458259556042197923639/160812500000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1910084876930335369043385273171847302939416195418467318905049477349099222001051485371648073613210882616254285782016926074016468132465911604779841532254611874951112229175951229040133379825302023148096895687507865486814275502070370194917979888439566 (-4819571611770433832411373/1286500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 977801231632612432172597618015138186088520083259823969344812972977258986730719284824682659809151898014234064024380125810020277037769338652287739854784386302634621926872339653007182769345715867905532327860207488093829372882524380021320985280925966 (-485475318040298726340873/128650000000000000000000:ℚ) true))))))))
  (.split 0 false
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2201052334290265831360494262135495754035630172862330389550581992594728547883292746989800560755392424241283922005851160932149493760585689532604504341605787616251440782608395265718608369904255564877308016235529869706726396746713808312453609627209995 (-972069014623629352311459/257300000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2052671144963763148834972824315302164672725642276917351720483084604271208257430251621577062272230536565850193541266568943876303651835123981577631028458811256347372545205985791293210435745028922517555706242579016363148486108029388510174853153841281 (-1206445215277529091902139/321625000000000000000000:ℚ) true)))
  (.split 0 true
  (.split 2 true
  (.split 1 false
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2416162818505077528061974717555589693378990979388720391666305211788804229022307705568862025972044087747526582744949267492171334412329223432484387205312224633528645592646331381297972147087584549953039538990814835477638101678610300991103532401565960 (-4877803537629877570023519/1286500000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 783552906870702732370202314221644392111848296519403621291547464947437390417406461038380852624764875705128346983323422899844728559698181025461442869016409659342369537292109532328029940254479366379569625059316331632545226952747263447289861642027274 (-2413396800857336405151117/643250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2406566035014143883763681943403086337048533237068358343771935774067489664561336326145137051662717448359748928515683502192532072336786892133175588491859436845722748376037859434425273618855221934305839269540362352137000957303989990744888279786275084 (-2402125388625088695437403/643250000000000000000000:ℚ) true))))
  (.split 2 false
  (.split 0 true
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 1116384216547830964152351088332889454117500816856635212380002664104156039015012906030877696565638814105860952802531465363343137226492740966019029517804249760278438363208846963446783793564881847941167912640238231286527178938014740226563623987634459 (-608971802638133818125039/160812500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1105393609664974422043866997334838055491788680190935781157799702061004533841626591207915110859897319878998913907302123991184478365209488267640742277261074352864292897287842770557317709518056211815227497483273070088453212662657368010819849496203548 (-4869932532769140397416471/1286500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2643077589692077378024833811841434349581846480497781969233382194037713070845682685431548636118539060761431587704994762018305485012325266122637228291583825944394303740244823465729439137185790482393737258257644895137559432279056863250026433445122341 (-4837367947698297043809483/1286500000000000000000000:ℚ) true)))
  (.split 1 true
  (.split 0 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 696859368394899279081971472362576077560696762267945230040589020444435562355740967506860069416893591694096378892967858638728059034692273689118318100632726871997819628252238535243206499617096217745704342708947356466680414977408840667634136323870995 (-4842239537185239015317589/1286500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2308064771371210547219174309371763125912539762660702949957519843204846427945220163893442971064556247402486778952523824330039423374196865610430961801143865922356064144533249841982441977941213562858755524577419454817830253870473385048140591247503633 (-192826152120432959905749/51460000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2131351553376440931204279618910067584592666614631906562621111134157525637022152786066993315322504973177634738207329071870826251571117526970872317245088906021204046988238703559456828456740334602477615107432100145976517154499111784456120666265592084 (-4828485276246940480349301/1286500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 486291182496241404995741659532923300965208589743802384180317982774174677868154429021400800255680483689419880980326305833462601829928441620786831838694728535360685734034425855330073070238865714036651481965394803065357366652492506188758661753139476 (-1211009780927405569366239/321625000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 2098290079190065911778361230311550521289650749831217798093878971469427225453796857030288166096675650856815291140603499682489482506993218076786575539408451240821360775078634474832691366421146183128167867949855430344398529441088713638676411949818146 (-975013945760752758229761/257300000000000000000000:ℚ) true))))
  (.split 0 true
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 1267686178524454442012928405495550311387034349082632322029740398619480094470228984908511201490621474917997695023355469782991488900255049034485662056054826016734433303997978643491872864405325523324290564319646172066344295705832596841563333058642191 (-4854077108235035571642663/1286500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1052337547216049273758121675990925294131899369818304877864139076120877530153724306587760793450332660842207559211587205103507177817482491811242836713481375571470166162348571949111145504081471305952858409437154313066386506840401392432234434024780060 (-48773054570759905599531/12865000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2320637156302817049089322276279641755691094751916631075842364131273590843073465214950702750163793184878074297242010924921695396330402900643436613220761903455990281551265612452211778739444535189308979455214251751495957663311604759523380768103342366 (-2417727945422731728794283/643250000000000000000000:ℚ) true)))
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2348676495603184991154529681121855858573022903626692420010489727451212522606668790082305152594301304837381876076050588709302641565021734646280457246043865823484978366323353313146550008655212481711711868116301159145762115333140702542050153119764753 (-4864259758429561977755523/1286500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1086974652375369655052764685920116929627891100936246230977888063815652693996181758637016671649953974244358455648234310848623165357655502380666105486701943025305545964912256574570841999451984417809190710763699539775742401523155980426512199162896661 (-4873821163900061871210279/1286500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1672724322524121080248795644415293088946328622732051671279896543844320038664447157419918436746079855634576435231381440318162634530309928764421417231308738833907599890048242346338758798829498802921475746511342829090169867534476385060314150621962530 (-1217518117119400141169511/321625000000000000000000:ℚ) true))))))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 724361906486488925612529698768307108186816144376426522079212680309501448803093052900438722220720002821337914637301191690287501978939920828698137706372792083686228388780778380705112421796801992239933100718209002278305862290368730845866874990030978 (-37941935531340355374033/10050781250000000000000:ℚ) true))
  (.split 0 true
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 1931258531635592352093388579091009662658354580422187712028563722805797354256045474059945561193423122360201019327226863788044200993029242801054750734314060884424928637329711080754827725090620345388443825803198172776817948037964735249040029056143490 (-1205759279249173311986931/321625000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1083203395321879795954048960066951576205992904904779014296085183927182274512916414771035288804214566290468737673577234087958294179410637876778150518431395871071092827904747931063307659635155695433003177331061848984361039746224688649889490677645442 (-1212871443427324863876279/321625000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1335036223881375489731822801276452408980385894886686270247355599259418407879408251847848608030506025303706781505652215548617099863107664271836073146823994330635425087971025611621598831762519137166647969956072534580693294044704985614225315982143618 (-2424393106665262440518049/643250000000000000000000:ℚ) true)))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 1931150124307195279207163318580725683098873721491753628945076999905025637001020675792080016389838798282874193459690937828278147087079435491814577918939056022723844699183559121049968146089461748979881420934798815115035274929305162345830163943760147 (-4812242136624565259013363/1286500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1000824010090287065031581332295816449427522765598897136450472520564106740863991400597317530732337031212987256614567669348676942201668073145218600635618901879846774746576816054101665551873475404284999963323906732950945074755700446037300251617923348 (-606167270673969280299111/160812500000000000000000:ℚ) true))))))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1651767091771687671352751871681468622725546310103330455241210039711564589320295917282974641797484460990203610393820959963476390938036151261249063134453706961785088650116122372851397676415195520954418881740167838970706363003316543379670361924587790 (-4865079277648251100010259/1286500000000000000000000:ℚ) true))
  (.split 2 true
  (.split 2 false
  (.split 0 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 912362093349339229694662488268701641665828479277224057928679885184562657186862659160868301330398899584019237706702832638310877089534699796053637596304219022406171145277275315573528078714466714518487774576751740176776000000078479499656434835001474 (-4872122872145657608111443/1286500000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2678126496836490249051098135338553131750035371488094943185585774247570054629215272989879526709701176549321808481341406815780650373474825160037229196481536292477309228957574184656308255021292537507573047209351246662415356765283410152140172431347999 (-962899635736428334206969/257300000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 182992378507680762129422764302805408092110994545928779767422758021749500189572802362262420467299342910858469757973111844375509645572788704449220541731560464501599718451138089893549597088534049023630330664204503750751197997559134718996014204518688 (-4848231354428879398474557/1286500000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 932568000366161749705927394325764260875410819046697944907116699059150403445747015563580800642536054807633728452156759506030951696134196138259114164721884017454930489285223219589423168818929629488455073180872073014656137530611103600465229104697629 (-2438003570111762977382421/643250000000000000000000:ℚ) true)))
  (.split 1 true
  (.split 0 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 506613284873943121586220845560895090845753130254392867903061242947182757485203301571904558562096878714248617026111131727852115544728899908130694910750948946138665197398712823967129118759097076015527519797543151490109102388270680999990745051844895 (-4858912500663133675176273/1286500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1290373055755073136651308805023778257300805822034958046281693034095610200085336168788810400227367299709497927261255709995742226836176934184582795702387998105632028261191319737305677322586612542154703384763763746202748924637728881398972924043100448 (-151698787456579813191447/40203125000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1780576877329746168721610040687811496397930512406917716216359670993392206185959164427399580719113413284970705131034629184388220774406689693802809646956828296043186794294529038825478771517377531001104227538946442253680410367582231760735080374227229 (-4838937071380763206732353/1286500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1110777015489200941058904526224709693422443998788215825966410962569965132915091132402784577810938316800347340840406654998507659619638408015224427470416567024943165294011183531066228539100103954721564102467498145281991321468453232976870830914818318 (-4871993859503177885561931/1286500000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 11 1924001809257700935122009300278000733174113182427539055609247831919708536570101659649686798912678052876581863938048943057620231941361120989704526938005302501418247016718 (-2430567033000192280646079/643250000000000000000000:ℚ) true))))))

private theorem cap_checked : ∀ j,ClippedCapPowers.Valid (model.capPower j) (model.caps j) (249/80:ℚ) := by
  decide +kernel

private def supportIndex {n : ℕ} (start : ℕ) (bound : start+n≤524) (j : Fin n) :
    Fin 524 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le bound⟩

private theorem supportThrough32 : ∀ j : Fin 32,((model.core.support (supportIndex 0 (by decide) j)).witness).Valid supportGrid310SharedP25D8N128 (25/17:ℚ) := by
  have packed : ∀ j : Fin 32,((model.core.support (supportIndex 0 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem supportThrough64 : ∀ j : Fin 32,((model.core.support (supportIndex 32 (by decide) j)).witness).Valid supportGrid310SharedP25D8N128 (25/17:ℚ) := by
  have packed : ∀ j : Fin 32,((model.core.support (supportIndex 32 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem supportThrough96 : ∀ j : Fin 32,((model.core.support (supportIndex 64 (by decide) j)).witness).Valid supportGrid310SharedP25D8N128 (25/17:ℚ) := by
  have packed : ∀ j : Fin 32,((model.core.support (supportIndex 64 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem supportThrough128 : ∀ j : Fin 32,((model.core.support (supportIndex 96 (by decide) j)).witness).Valid supportGrid310SharedP25D8N128 (25/17:ℚ) := by
  have packed : ∀ j : Fin 32,((model.core.support (supportIndex 96 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem supportThrough160 : ∀ j : Fin 32,((model.core.support (supportIndex 128 (by decide) j)).witness).Valid supportGrid310SharedP25D8N128 (25/17:ℚ) := by
  have packed : ∀ j : Fin 32,((model.core.support (supportIndex 128 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem supportThrough192 : ∀ j : Fin 32,((model.core.support (supportIndex 160 (by decide) j)).witness).Valid supportGrid310SharedP25D8N128 (25/17:ℚ) := by
  have packed : ∀ j : Fin 32,((model.core.support (supportIndex 160 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem supportThrough224 : ∀ j : Fin 32,((model.core.support (supportIndex 192 (by decide) j)).witness).Valid supportGrid310SharedP25D8N128 (25/17:ℚ) := by
  have packed : ∀ j : Fin 32,((model.core.support (supportIndex 192 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem supportThrough256 : ∀ j : Fin 32,((model.core.support (supportIndex 224 (by decide) j)).witness).Valid supportGrid310SharedP25D8N128 (25/17:ℚ) := by
  have packed : ∀ j : Fin 32,((model.core.support (supportIndex 224 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem supportThrough288 : ∀ j : Fin 32,((model.core.support (supportIndex 256 (by decide) j)).witness).Valid supportGrid310SharedP25D8N128 (25/17:ℚ) := by
  have packed : ∀ j : Fin 32,((model.core.support (supportIndex 256 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem supportThrough320 : ∀ j : Fin 32,((model.core.support (supportIndex 288 (by decide) j)).witness).Valid supportGrid310SharedP25D8N128 (25/17:ℚ) := by
  have packed : ∀ j : Fin 32,((model.core.support (supportIndex 288 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem supportThrough352 : ∀ j : Fin 32,((model.core.support (supportIndex 320 (by decide) j)).witness).Valid supportGrid310SharedP25D8N128 (25/17:ℚ) := by
  have packed : ∀ j : Fin 32,((model.core.support (supportIndex 320 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem supportThrough384 : ∀ j : Fin 32,((model.core.support (supportIndex 352 (by decide) j)).witness).Valid supportGrid310SharedP25D8N128 (25/17:ℚ) := by
  have packed : ∀ j : Fin 32,((model.core.support (supportIndex 352 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem supportThrough416 : ∀ j : Fin 32,((model.core.support (supportIndex 384 (by decide) j)).witness).Valid supportGrid310SharedP25D8N128 (25/17:ℚ) := by
  have packed : ∀ j : Fin 32,((model.core.support (supportIndex 384 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem supportThrough448 : ∀ j : Fin 32,((model.core.support (supportIndex 416 (by decide) j)).witness).Valid supportGrid310SharedP25D8N128 (25/17:ℚ) := by
  have packed : ∀ j : Fin 32,((model.core.support (supportIndex 416 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem supportThrough480 : ∀ j : Fin 32,((model.core.support (supportIndex 448 (by decide) j)).witness).Valid supportGrid310SharedP25D8N128 (25/17:ℚ) := by
  have packed : ∀ j : Fin 32,((model.core.support (supportIndex 448 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem supportThrough512 : ∀ j : Fin 32,((model.core.support (supportIndex 480 (by decide) j)).witness).Valid supportGrid310SharedP25D8N128 (25/17:ℚ) := by
  have packed : ∀ j : Fin 32,((model.core.support (supportIndex 480 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem supportThrough524 : ∀ j : Fin 12,((model.core.support (supportIndex 512 (by decide) j)).witness).Valid supportGrid310SharedP25D8N128 (25/17:ℚ) := by
  have packed : ∀ j : Fin 12,((model.core.support (supportIndex 512 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem support_checked : ∀ j,((model.core.support j).witness).Valid supportGrid310SharedP25D8N128 (25/17:ℚ) := by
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
  by_cases h524 : j.val<524
  · let offset : Fin 12 := ⟨j.val-512,by omega⟩
    have atIndex : supportIndex 512 (by decide) offset=j := by
      apply Fin.ext
      change 512+(j.val-512)=j.val
      omega
    have valid := supportThrough524 offset
    rwa [atIndex] at valid
  omega

private def packedTree0 : ClippedChartTree 524 41 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 1154604467822226071601351575437251593020269908197850555219614575908991044029938207274217071276346492504174609986041174081864906373244620060633938448956455596103609294666705952373682801385398310453956024626008118804754358718666034316477934124052610 (-484219875410274585651861/128650000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2064810369426546211550845864692459304901162627132136588854429416324564469154767003458995863030231323809443209436688546082814717887969382726865570623043178215458838228741029244959447929666130994640702273996131064868244866194919745360352922099171457 (-4822913824280619425870757/1286500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 167025166774865864474646156271264187047429237820192164521267056188042642911720616901011693926725919447029212984099208579118255384891606201082209045274406884003511913352139157498280091210226308395022356160553786768332135459455453566582544462553217 (-607910640835698564700563/160812500000000000000000:ℚ) true)))

private theorem packedTree0OK : packedTree0.checkList model ((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 0 true false)=true := by
  decide +kernel

private def packedTree1 : ClippedChartTree 524 41 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 2131710454043904684918249279456734847002000914152736334533146661751010899955329465864789998779447543624440674986438874716486936948609788435595390071273456683632652629339416448704192053897673322565689006921732405990371845233839429400445535408509191 (-14970390276834107724939/4020312500000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 109593714746060115993019059747991674202367442675990764680344940595523916019710192794519572224052980362561260412059500476081718770119073781970937931427823158075474196454154979201266260886039545450802021981275312020306901142177965414343297127157889 (-2436735274075985615860149/643250000000000000000000:ℚ) true))

private theorem packedTree1OK : packedTree1.checkList model ((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 0 true true)=true := by
  decide +kernel

private def packedTree2 : ClippedChartTree 524 41 4 :=
  .split 0 true packedTree0 packedTree1

private theorem packedTree2OK : packedTree2.checkList model (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree0OK,packedTree1OK⟩

private def packedTree3 : ClippedChartTree 524 41 4 :=
  .split 0 false
  (.leaf (decodeClippedLeaf 16 212295514918530108944918475308260019620046032773384146938247409983024707332909953228891021445121710580818945655808256375486890408965535969939585432917786319435155896992303709566041289170109066202527830000748297043778419831100040316127034826707201 (-2428795733165439544663623/643250000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 618659734241604459481051784665154366655383930833029214413595565602509867688765075474505666929401777831122450248995364892396811660557058019763383630623326018582169542164653802084583266167251543162349013561367241575270719390524466652304210533437701 (-962584738822448400505119/257300000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 12 1819052008509190359354488928388614773301267628998301963486802607640922751222362192022501027876264734065778937772019506252083111179384095823493825995291565148994184014173742731570364676 (-4870326921224922340999371/1286500000000000000000000:ℚ) true)))

private theorem packedTree3OK : packedTree3.checkList model (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 2 false true)=true := by
  decide +kernel

private def packedTree4 : ClippedChartTree 524 41 4 :=
  .split 2 false packedTree2 packedTree3

private theorem packedTree4OK : packedTree4.checkList model ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree2OK,packedTree3OK⟩

private def packedTree5 : ClippedChartTree 524 41 4 :=
  .leaf (decodeClippedLeaf 12 6381973766473357644755584373024008241464113015084142092356776722474819492816850597414330601404839955010004695946911634778573065049343658245099049455859425221411646966574027234667811074 (-4871654856760728686140149/1286500000000000000000000:ℚ) true)

private theorem packedTree5OK : packedTree5.checkList model ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree6 : ClippedChartTree 524 41 4 :=
  .split 2 true packedTree4 packedTree5

private theorem packedTree6OK : packedTree6.checkList model (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree4OK,packedTree5OK⟩

private def packedTree7 : ClippedChartTree 524 41 4 :=
  .split 1 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3212300976772907667646041467792215378946477354666145542894092100159085027843644184773095104524061099214364982022224517073318718147874282490227048933334119381973884301652283541422706298664673268679857982302898449749966640161402097796624015646474369 (-4759822211208358131426243/1286500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2726343951077899907081211639342844059924181568969969083270676146012638657339680014062707216496806507004017784889666132486500106832209030639324941390236028006779920257623522135014543163448286410900901065695841612975561175660710396390492979081400581 (-1219500280862364279042231/321625000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3174589343927539690856103375747081606636868600867079446716370022622779541691877464776315463261924639384333211019426621793222874074173733367056031150699484307642099063235169894698542463972707974460171567705537545455828317827197370140667147861450881 (-4815166704276971824089147/1286500000000000000000000:ℚ) true))

private theorem packedTree7OK : packedTree7.checkList model ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 false true).bisect 2 false false)=true := by
  decide +kernel

private def packedTree8 : ClippedChartTree 524 41 4 :=
  .split 2 true
  (.split 1 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2418791865523760197245205963857782458446268133647013089923141173699851230878874788822065971780233508668816579509461911232384322282017614892271878530045482675591951536533083206249934976794201266872996000617617094611462790373205509484760654044274817 (-119459937045401496061281/32162500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1181947754975367759451827941858075242334537698053565150019861769533826800629284816808804046048853154054100655521751677180612544954135978490217101991032551061734575238951640194448059193508155295590994875505123906991393204573210399381687644618694916 (-975622945600217152385271/257300000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2511674910256089579437159306211256116740025722091133636824513983470516547022664730167491086507070186683116199444840154931445128932879081093206165808369044900236378081194560605081722775146216309676406548553527216469465656600985862483306737554993281 (-4847040149603746577851971/1286500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1810668272024901739244741349568815548013164263474853294342362374441896451741839971311810407787708621460259488549521584979724723698735363634539963409547072473924326987567895244971574591747638506330325998440391015729790711507921550371769082189861122 (-304726540012114565118681/80406250000000000000000:ℚ) true))

private theorem packedTree8OK : packedTree8.checkList model ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 false true).bisect 2 false true)=true := by
  decide +kernel

private def packedTree9 : ClippedChartTree 524 41 4 :=
  .split 2 false packedTree7 packedTree8

private theorem packedTree9OK : packedTree9.checkList model (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree7OK,packedTree8OK⟩

private def packedTree10 : ClippedChartTree 524 41 4 :=
  .split 1 false packedTree6 packedTree9

private theorem packedTree10OK : packedTree10.checkList model ((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree6OK,packedTree9OK⟩

private def packedTree11 : ClippedChartTree 524 41 4 :=
  .split 0 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3214539267727050541857720937052320983258541868643871402997834297237513879878673424496050422911256048550908735578908615332324915777204819944997807342053381794965257985237031841949203520220924828307449860272854154689481853947909952066749900499665024 (-952627752788621180517231/257300000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2802859182272813718644437660566798020159402235920823186350996519706533765698829218678178636344126216439154206836445953826350521293425399076061857356197874313613459100936588034574144178254542858947322222936445819945185819980521692233096124073660682 (-78674001800923845660231/20750000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3223510872771039171205156879828646898574812205957593935822518464514120643906339769145119590634179248534711143623765859389567173612560173660364229079925714626619566293561550168257740390805727418356510352620931892803239157429334284204874290673111308 (-4826037981356564454943473/1286500000000000000000000:ℚ) true))

private theorem packedTree11OK : packedTree11.checkList model ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false true).bisect 1 false false).bisect 2 false false)=true := by
  decide +kernel

private def packedTree12 : ClippedChartTree 524 41 4 :=
  .split 2 true
  (.split 0 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2853754938280142577236106783767425931108870538597107975006117431860783630911942881851965689436039488650020524606060657445402047914967540008406908019236524111978136263678245359499997845682023004150593111256525304996229914523450486086836434493415552 (-154072317421020256594227/41500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1188707142043522889156792917320118371324830942904819160645630892871252658025530384421022998965267302049535497917262139520754217910657272465622784847313058302423264092364316662653541623134751415337559218314087464147027290487896448348179584601342218 (-1219530959660896938141207/321625000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2880123419026446127775881746531849221275142566515442494683115069722614702054405874428282815299630281568744651928137691234734202838416171623334931207309024941444406047573651242909780489231091826246386471202461611752018558372086461656250580273123458 (-606436579743894023038353/160812500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2179867166841339315568577641088297912535843826767876026144581382333460561327261252235175830287302922145826938760838693414580440654766919023598850897060355198918268693140378440946851307376087035431039980665983102560564658352932967472103815838191746 (-2437728566168686503479079/643250000000000000000000:ℚ) true))

private theorem packedTree12OK : packedTree12.checkList model ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false true).bisect 1 false false).bisect 2 false true)=true := by
  decide +kernel

private def packedTree13 : ClippedChartTree 524 41 4 :=
  .split 2 false packedTree11 packedTree12

private theorem packedTree13OK : packedTree13.checkList model (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false true).bisect 1 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree11OK,packedTree12OK⟩

private def packedTree14 : ClippedChartTree 524 41 4 :=
  .split 1 false
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 181854179700305702077531223577629333304598104778330645423035476127419522465414627653201212140054813942742117329528401897240810047919080779083515844437747346127845263914942146121099048360472175278820198106105859437980942780881703020394827011289359 (-4866033553972209434655567/1286500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 92874319728897672846980704775641377646714818409446625538435694937929837488223647016138282275029206400685618764264831277586357998629359912629448465783973830644645369779874549254763052990564516807407534050314294965948945705771433355681505850503299 (-2436429807976731606248169/643250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2955363418508002911358672583702378990669117123510400784772920379729734595284736549369683871331547010908286762259553329035426944945983265257164566217397477276735535572830014233474931991242494763413490069963238337345582460234837843224135605619151120 (-4877245742717189519872563/1286500000000000000000000:ℚ) true))

private theorem packedTree14OK : packedTree14.checkList model ((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false true).bisect 1 false true).bisect 0 false false).bisect 2 true false).bisect 2 false false)=true := by
  decide +kernel

private def packedTree15 : ClippedChartTree 524 41 4 :=
  .split 1 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 296438980671590571667520010790333635816875847476943219686799496064665350850366525407917655074407767674753307884394972915475547469548610842592378328019920129267000644133791775157979032930323671906738880675782003050131635249782556029319769357066368 (-4853812918788484923554661/1286500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1306458885213386042675269323059201293866988513759128808326367120262773428401914177289076550613028235072055114382150896360827084243265736714146436468683519627851311084185981182690507996113691828816099471768883959047476877962211510600306931130835210 (-4872578967254705878367817/1286500000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 663206889335547522038018333573073724810385109644785775188861678379805753994005973040342014756462882473874641732260458543930115453526214181667511971098263431224995305497421433080225322883441656324116331333395915835425963856277723133981053350334730 (-4863767515405914326600259/1286500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1120612987950983293318201238143843286673152355194104637111022553072599300189647350842142037184032723118081546470978046527806351156429360934837293805935486524968507695264992689773441822151368925435074552791010668088186212197852875314190010495684880 (-4873206866773697168403951/1286500000000000000000000:ℚ) true)))

private theorem packedTree15OK : packedTree15.checkList model ((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false true).bisect 1 false true).bisect 0 false false).bisect 2 true false).bisect 2 false true)=true := by
  decide +kernel

private def packedTree16 : ClippedChartTree 524 41 4 :=
  .split 2 false packedTree14 packedTree15

private theorem packedTree16OK : packedTree16.checkList model (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false true).bisect 1 false true).bisect 0 false false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree14OK,packedTree15OK⟩

private def packedTree17 : ClippedChartTree 524 41 4 :=
  .leaf (decodeClippedLeaf 16 1105265146199415662718872748608192080230241481508704725782659409534315354765857948703650683356198274536587844687028082214075540829712681969675888159862881859909811900733072580052475518402099511062453963827381224967000767747485858977572800142659850 (-78175568658304370476347/20750000000000000000000:ℚ) true)

private theorem packedTree17OK : packedTree17.checkList model (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false true).bisect 1 false true).bisect 0 false false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree18 : ClippedChartTree 524 41 4 :=
  .split 2 true packedTree16 packedTree17

private theorem packedTree18OK : packedTree18.checkList model ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false true).bisect 1 false true).bisect 0 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree16OK,packedTree17OK⟩

private def packedTree19 : ClippedChartTree 524 41 4 :=
  .split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2950169920860456266713673680689165256160113435643854286533798342058229658651369003597588658349414163931055386768505147502753464026869669456191887784229697052462465678835751039263367110478357293731819942366662628113386897870905356746845741081579788 (-1219344692005891198740351/321625000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 12 1733213213055232093169524094865201176993369559107321535496716067094342536386121023054242918227842497028366321000424655383371643886494058643896913214899892752222969806657408317753049356 (-243814064080237455677307/64325000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1449802493823572652390686374913636419247587168572502570798439705821303339161587681810660220107657897369332124272952014366596366143862420148903644866021022593331375614742917361626695402896358139364554444347717824981534123253966559186971317179101452 (-487773025508537599823751/128650000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 12 8359965832824177920263537256182963657674510966928891674466469566828317627779041076415020856292577360735503716089760592246006992001772937758493862507206400384708154165672581367225471244 (-965623366108159740348543/257300000000000000000000:ℚ) true)))

private theorem packedTree19OK : packedTree19.checkList model (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false true).bisect 1 false true).bisect 0 false true).bisect 2 true false)=true := by
  decide +kernel

private def packedTree20 : ClippedChartTree 524 41 4 :=
  .leaf (decodeClippedLeaf 16 957652211113920114446750327612392530584668536483156476902465807975786080953037767569181917867762211079560157734292908815504150872528930791670500179667156406692830316635754008725741092126215435881983783113298107932573187404521511362941966189596801 (-4860404929842086943655557/1286500000000000000000000:ℚ) true)

private theorem packedTree20OK : packedTree20.checkList model (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false true).bisect 1 false true).bisect 0 false true).bisect 2 true true)=true := by
  decide +kernel

private def packedTree21 : ClippedChartTree 524 41 4 :=
  .split 2 true packedTree19 packedTree20

private theorem packedTree21OK : packedTree21.checkList model ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false true).bisect 1 false true).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree19OK,packedTree20OK⟩

private def packedTree22 : ClippedChartTree 524 41 4 :=
  .split 0 false packedTree18 packedTree21

private theorem packedTree22OK : packedTree22.checkList model (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false true).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree18OK,packedTree21OK⟩

private def packedTree23 : ClippedChartTree 524 41 4 :=
  .split 1 false packedTree13 packedTree22

private theorem packedTree23OK : packedTree23.checkList model ((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree13OK,packedTree22OK⟩

private def packedTree24 : ClippedChartTree 524 41 4 :=
  .split 0 false packedTree10 packedTree23

private theorem packedTree24OK : packedTree24.checkList model (((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree10OK,packedTree23OK⟩

private def packedTree25 : ClippedChartTree 524 41 4 :=
  .split 2 false
  (.leaf (decodeClippedLeaf 16 3010710438806317943399385987095123789654752675132956099820679129896154329238281482805750519731903254110093791877663054414615212512893737525459292283581047117949934203532512869945163745062878468596636301346559160405454650509994309562149967744618761 (-971615679239943305852031/257300000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1594860303081637591101290369753050560978483587672176293147468647741927558874897382505693173181932048666918404525070688679624568777922095714598572543675081315172744219036230188061148338282677833664478775551683079176317417297554074330262518900871433 (-4830094349604576196769211/1286500000000000000000000:ℚ) true))

private theorem packedTree25OK : packedTree25.checkList model ((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 1 false false)=true := by
  decide +kernel

private def packedTree26 : ClippedChartTree 524 41 4 :=
  .split 2 false
  (.leaf (decodeClippedLeaf 16 2193563008017161012010521602946481553414222381674798962219635602846435964393269194301074381623367950196469205280962699896829881284340967493759837674580610586376787344322624279215174534262522881278395337009967186511833149340183744895137934237114498 (-2439017767763942658333567/643250000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 766179812016735758667978140629493480431632783941025494845120282351843422975977216595824922576557726136612883463160599272063976855001928765849461473653208870276125805654107710514048424748601707568178628391226266504365673390522094921391098044326018 (-482879391048210983650677/128650000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2385508601716696898316981219109093850539301751802728376693463976205481773274504021451243819056355326702526367013351523942670780423680584639630105449513132481639994916015522801837908334993379262604059394092321286767009383014668706930883569862701186 (-2406803584224448135207023/643250000000000000000000:ℚ) true)))

private theorem packedTree26OK : packedTree26.checkList model ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 1 false true).bisect 2 true false).bisect 0 false false)=true := by
  decide +kernel

private def packedTree27 : ClippedChartTree 524 41 4 :=
  .split 0 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1136861949340518752913227377643290423102204651780217182165786896243185781551034523178953518445318830808371546740004858728749178088950575198907145641285093556087599062562473596952251267067258059458171252046542056799965886023577900296510776924852506 (-243565453107136583989857/64325000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 946308043184532804088076839398748315043287173448461235633348266945644555822089134629239681935667326891878682035079980013541723114787441897755722552020778720640332360352377707451946972677302409910179442642697554069722514521497132480364377615761538 (-4873842460963562517403173/1286500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2063497369662691250191539764214342290318013145861362612976344911206605019765697904896587636001333976813564575524812049981435070382418650365191655524300759314857991231153643065980108365899791118834069138029410763378881410666508639797062314351427869 (-4871669730500214216037563/1286500000000000000000000:ℚ) true))

private theorem packedTree27OK : packedTree27.checkList model ((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 1 false true).bisect 2 true false).bisect 0 false true).bisect 2 false false).bisect 1 true false)=true := by
  decide +kernel

private def packedTree28 : ClippedChartTree 524 41 4 :=
  .split 1 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 649390190398130178404796137165469839182864962091908557778853602215903866376840451633835595697408426325306900342229595512962540955696575569735436945597683955446809728286290124435937652704775108158398592837261722090876214818566483924565100892934431 (-4841661774304451956466211/1286500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1889373685491702843122867396925880177784607936639743303512747055072448232909482500260039078387575460121946359866342222669198241471851784468258885555122255213712637639832882366259406962643659386444181246571017091517540668853098058502530132300550432 (-120837516902856578978793/32162500000000000000000:ℚ) true)))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2277330147705665028549969923752086667378240549843554143538276282782810511438115218248026015701504227233076038986167654855766138308591379110573327448228940354244544700621786814160367978659981040496566775365217155202940017158464705078077543436669215 (-37740927864472974893547/10050781250000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 514957992373515959653317501490211609373011799762177952890883993200839211097012334983076299061053808028278140471554257149094833791197460758540369525552199035254032686448594087585675695294639921257290301307357922504337451412473361763104579813003553 (-303687275608040683630617/80406250000000000000000:ℚ) true)))

private theorem packedTree28OK : packedTree28.checkList model (((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 1 false true).bisect 2 true false).bisect 0 false true).bisect 2 false false).bisect 1 true true).bisect 0 true false)=true := by
  decide +kernel

private def packedTree29 : ClippedChartTree 524 41 4 :=
  .leaf (decodeClippedLeaf 16 1743619771992549209540222263276543776627654308228273699605626448419395550007142344926146049755422247455562965718385373304063878334620648763143009547067735075229987096681519574076628343177219633842141879153476334072320552529330046914283270849802370 (-4878008350942587112415373/1286500000000000000000000:ℚ) true)

private theorem packedTree29OK : packedTree29.checkList model (((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 1 false true).bisect 2 true false).bisect 0 false true).bisect 2 false false).bisect 1 true true).bisect 0 true true)=true := by
  decide +kernel

private def packedTree30 : ClippedChartTree 524 41 4 :=
  .split 0 true packedTree28 packedTree29

private theorem packedTree30OK : packedTree30.checkList model ((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 1 false true).bisect 2 true false).bisect 0 false true).bisect 2 false false).bisect 1 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree28OK,packedTree29OK⟩

private def packedTree31 : ClippedChartTree 524 41 4 :=
  .split 1 true packedTree27 packedTree30

private theorem packedTree31OK : packedTree31.checkList model (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 1 false true).bisect 2 true false).bisect 0 false true).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree27OK,packedTree30OK⟩

private def packedTree32 : ClippedChartTree 524 41 4 :=
  .split 0 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1534511829160829227401541471139549040472527951064680952263244440883877738110388428004741540532537810269496001119821771330440112651741082528083488254479874618333128365192387165773735069189769269038034213577888790735489761688893368285553860578005274 (-485213631253715669950071/128650000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1054435757773239640077084352803947373333519280895195909152094415383781037422081785359609475811902549476132018846772550116251909397332499474378724910327419380395383406801987264632813033039872661902305369486356290869578519248225623924643372026253442 (-194769783032188887268731/51460000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2807739699992916879352591413810758951427553318992411380178279682443748298069802718435628696984360059127773747655660949939417581897947864743848001424753491322221868026610685052442990711409808670499171359045374194658821823229910490634063883362259229 (-156892289614836995679501/41500000000000000000000:ℚ) true))

private theorem packedTree32OK : packedTree32.checkList model ((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 1 false true).bisect 2 true false).bisect 0 false true).bisect 2 false true).bisect 1 true false)=true := by
  decide +kernel

private def packedTree33 : ClippedChartTree 524 41 4 :=
  .split 0 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1948540436182802778677322948527128736136420631944491565017325889844059610262862420806704038022514998860234435538670568253221656466605053572653919996340339373846563860260595142391764196860823263346074441517863927714144629471984633812838850414166298 (-1217437104194503105400709/321625000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1230301512808679945784010515135362214911444958783432969218686087976728815220076571514894425239496767112452723601109897138163587839378501435062772424497315668407726228480435195310914988877073980668568550345147354744549547209841174759757142080508186 (-974527444668327492397257/257300000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1678729885351253701376745852830825192712269072864520980946849051401318143460833327809281264875544202133897694686262132961004524402567209834430068175684209667771942341823046605387349430379687274634568844614365955542848614703077659780869303452979485 (-157024953835550028027201/41500000000000000000000:ℚ) true))

private theorem packedTree33OK : packedTree33.checkList model ((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 1 false true).bisect 2 true false).bisect 0 false true).bisect 2 false true).bisect 1 true true)=true := by
  decide +kernel

private def packedTree34 : ClippedChartTree 524 41 4 :=
  .split 1 true packedTree32 packedTree33

private theorem packedTree34OK : packedTree34.checkList model (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 1 false true).bisect 2 true false).bisect 0 false true).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree32OK,packedTree33OK⟩

private def packedTree35 : ClippedChartTree 524 41 4 :=
  .split 2 false packedTree31 packedTree34

private theorem packedTree35OK : packedTree35.checkList model ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 1 false true).bisect 2 true false).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree31OK,packedTree34OK⟩

private def packedTree36 : ClippedChartTree 524 41 4 :=
  .split 0 false packedTree26 packedTree35

private theorem packedTree36OK : packedTree36.checkList model (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 1 false true).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree26OK,packedTree35OK⟩

private def packedTree37 : ClippedChartTree 524 41 4 :=
  .leaf (decodeClippedLeaf 16 1169514903455155547783096594526214565709476119520108697160937533141055316374061281857712381911831655965411566888549205440107092044314298771378152096735064003282180936992636952785209321951470837671086983383849568000073601316755398816088551630811266 (-303183642102953840002053/80406250000000000000000:ℚ) true)

private theorem packedTree37OK : packedTree37.checkList model ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 1 false true).bisect 2 true true).bisect 0 false false)=true := by
  decide +kernel

private def packedTree38 : ClippedChartTree 524 41 4 :=
  .split 0 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1485383279306733634656562539540559889817644764402799601963332694294920638051062022236862512730672985516050986473416689657182369913554153712493254018125806785145643993994278824646232703762037936150934810155581080184895271846219169606080648951255322 (-2405937641346777983449869/643250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 837394570816932026220559850990709153538516627309944385958376764669257436872100446812356614421970497615704987344051039072653600248537445835693601715945029901204839707138594559256114942378424365745121617325766375313423383720345606663374183222227226 (-1214439177431208390285141/321625000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1275194258588152151017699272938635347581448647841912846946322962733976074522630463569927492017699559238515679620597252957004638135073871223795774708153277572381170330701362365796097682822199443364485093215253209668388150604884160062490100599394433 (-607458259556042197923639/160812500000000000000000:ℚ) true))

private theorem packedTree38OK : packedTree38.checkList model (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 1 false true).bisect 2 true true).bisect 0 false true).bisect 1 true false)=true := by
  decide +kernel

private def packedTree39 : ClippedChartTree 524 41 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 1910084876930335369043385273171847302939416195418467318905049477349099222001051485371648073613210882616254285782016926074016468132465911604779841532254611874951112229175951229040133379825302023148096895687507865486814275502070370194917979888439566 (-4819571611770433832411373/1286500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 977801231632612432172597618015138186088520083259823969344812972977258986730719284824682659809151898014234064024380125810020277037769338652287739854784386302634621926872339653007182769345715867905532327860207488093829372882524380021320985280925966 (-485475318040298726340873/128650000000000000000000:ℚ) true))

private theorem packedTree39OK : packedTree39.checkList model (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 1 false true).bisect 2 true true).bisect 0 false true).bisect 1 true true)=true := by
  decide +kernel

private def packedTree40 : ClippedChartTree 524 41 4 :=
  .split 1 true packedTree38 packedTree39

private theorem packedTree40OK : packedTree40.checkList model ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 1 false true).bisect 2 true true).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree38OK,packedTree39OK⟩

private def packedTree41 : ClippedChartTree 524 41 4 :=
  .split 0 false packedTree37 packedTree40

private theorem packedTree41OK : packedTree41.checkList model (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 1 false true).bisect 2 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree37OK,packedTree40OK⟩

private def packedTree42 : ClippedChartTree 524 41 4 :=
  .split 2 true packedTree36 packedTree41

private theorem packedTree42OK : packedTree42.checkList model ((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree36OK,packedTree41OK⟩

private def packedTree43 : ClippedChartTree 524 41 4 :=
  .split 1 false packedTree25 packedTree42

private theorem packedTree43OK : packedTree43.checkList model (((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree25OK,packedTree42OK⟩

private def packedTree44 : ClippedChartTree 524 41 4 :=
  .split 0 true packedTree24 packedTree43

private theorem packedTree44OK : packedTree44.checkList model ((tailRatioRanges (1:ℚ)).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree24OK,packedTree43OK⟩

private def packedTree45 : ClippedChartTree 524 41 4 :=
  .split 2 false
  (.leaf (decodeClippedLeaf 16 2201052334290265831360494262135495754035630172862330389550581992594728547883292746989800560755392424241283922005851160932149493760585689532604504341605787616251440782608395265718608369904255564877308016235529869706726396746713808312453609627209995 (-972069014623629352311459/257300000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2052671144963763148834972824315302164672725642276917351720483084604271208257430251621577062272230536565850193541266568943876303651835123981577631028458811256347372545205985791293210435745028922517555706242579016363148486108029388510174853153841281 (-1206445215277529091902139/321625000000000000000000:ℚ) true))

private theorem packedTree45OK : packedTree45.checkList model (((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 false false)=true := by
  decide +kernel

private def packedTree46 : ClippedChartTree 524 41 4 :=
  .split 2 false
  (.leaf (decodeClippedLeaf 16 2416162818505077528061974717555589693378990979388720391666305211788804229022307705568862025972044087747526582744949267492171334412329223432484387205312224633528645592646331381297972147087584549953039538990814835477638101678610300991103532401565960 (-4877803537629877570023519/1286500000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 783552906870702732370202314221644392111848296519403621291547464947437390417406461038380852624764875705128346983323422899844728559698181025461442869016409659342369537292109532328029940254479366379569625059316331632545226952747263447289861642027274 (-2413396800857336405151117/643250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2406566035014143883763681943403086337048533237068358343771935774067489664561336326145137051662717448359748928515683502192532072336786892133175588491859436845722748376037859434425273618855221934305839269540362352137000957303989990744888279786275084 (-2402125388625088695437403/643250000000000000000000:ℚ) true)))

private theorem packedTree46OK : packedTree46.checkList model ((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 false true).bisect 0 true false).bisect 2 true false).bisect 1 false false)=true := by
  decide +kernel

private def packedTree47 : ClippedChartTree 524 41 4 :=
  .split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 1116384216547830964152351088332889454117500816856635212380002664104156039015012906030877696565638814105860952802531465363343137226492740966019029517804249760278438363208846963446783793564881847941167912640238231286527178938014740226563623987634459 (-608971802638133818125039/160812500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1105393609664974422043866997334838055491788680190935781157799702061004533841626591207915110859897319878998913907302123991184478365209488267640742277261074352864292897287842770557317709518056211815227497483273070088453212662657368010819849496203548 (-4869932532769140397416471/1286500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2643077589692077378024833811841434349581846480497781969233382194037713070845682685431548636118539060761431587704994762018305485012325266122637228291583825944394303740244823465729439137185790482393737258257644895137559432279056863250026433445122341 (-4837367947698297043809483/1286500000000000000000000:ℚ) true))

private theorem packedTree47OK : packedTree47.checkList model ((((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 false true).bisect 0 true false).bisect 2 true false).bisect 1 false true).bisect 2 false false).bisect 0 true false)=true := by
  decide +kernel

private def packedTree48 : ClippedChartTree 524 41 4 :=
  .split 0 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 696859368394899279081971472362576077560696762267945230040589020444435562355740967506860069416893591694096378892967858638728059034692273689118318100632726871997819628252238535243206499617096217745704342708947356466680414977408840667634136323870995 (-4842239537185239015317589/1286500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2308064771371210547219174309371763125912539762660702949957519843204846427945220163893442971064556247402486778952523824330039423374196865610430961801143865922356064144533249841982441977941213562858755524577419454817830253870473385048140591247503633 (-192826152120432959905749/51460000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2131351553376440931204279618910067584592666614631906562621111134157525637022152786066993315322504973177634738207329071870826251571117526970872317245088906021204046988238703559456828456740334602477615107432100145976517154499111784456120666265592084 (-4828485276246940480349301/1286500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 486291182496241404995741659532923300965208589743802384180317982774174677868154429021400800255680483689419880980326305833462601829928441620786831838694728535360685734034425855330073070238865714036651481965394803065357366652492506188758661753139476 (-1211009780927405569366239/321625000000000000000000:ℚ) true)))

private theorem packedTree48OK : packedTree48.checkList model (((((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 false true).bisect 0 true false).bisect 2 true false).bisect 1 false true).bisect 2 false false).bisect 0 true true).bisect 1 true false)=true := by
  decide +kernel

private def packedTree49 : ClippedChartTree 524 41 4 :=
  .leaf (decodeClippedLeaf 16 2098290079190065911778361230311550521289650749831217798093878971469427225453796857030288166096675650856815291140603499682489482506993218076786575539408451240821360775078634474832691366421146183128167867949855430344398529441088713638676411949818146 (-975013945760752758229761/257300000000000000000000:ℚ) true)

private theorem packedTree49OK : packedTree49.checkList model (((((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 false true).bisect 0 true false).bisect 2 true false).bisect 1 false true).bisect 2 false false).bisect 0 true true).bisect 1 true true)=true := by
  decide +kernel

private def packedTree50 : ClippedChartTree 524 41 4 :=
  .split 1 true packedTree48 packedTree49

private theorem packedTree50OK : packedTree50.checkList model ((((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 false true).bisect 0 true false).bisect 2 true false).bisect 1 false true).bisect 2 false false).bisect 0 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree48OK,packedTree49OK⟩

private def packedTree51 : ClippedChartTree 524 41 4 :=
  .split 0 true packedTree47 packedTree50

private theorem packedTree51OK : packedTree51.checkList model (((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 false true).bisect 0 true false).bisect 2 true false).bisect 1 false true).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree47OK,packedTree50OK⟩

private def packedTree52 : ClippedChartTree 524 41 4 :=
  .split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 1267686178524454442012928405495550311387034349082632322029740398619480094470228984908511201490621474917997695023355469782991488900255049034485662056054826016734433303997978643491872864405325523324290564319646172066344295705832596841563333058642191 (-4854077108235035571642663/1286500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1052337547216049273758121675990925294131899369818304877864139076120877530153724306587760793450332660842207559211587205103507177817482491811242836713481375571470166162348571949111145504081471305952858409437154313066386506840401392432234434024780060 (-48773054570759905599531/12865000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2320637156302817049089322276279641755691094751916631075842364131273590843073465214950702750163793184878074297242010924921695396330402900643436613220761903455990281551265612452211778739444535189308979455214251751495957663311604759523380768103342366 (-2417727945422731728794283/643250000000000000000000:ℚ) true))

private theorem packedTree52OK : packedTree52.checkList model ((((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 false true).bisect 0 true false).bisect 2 true false).bisect 1 false true).bisect 2 false true).bisect 0 true false)=true := by
  decide +kernel

private def packedTree53 : ClippedChartTree 524 41 4 :=
  .split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2348676495603184991154529681121855858573022903626692420010489727451212522606668790082305152594301304837381876076050588709302641565021734646280457246043865823484978366323353313146550008655212481711711868116301159145762115333140702542050153119764753 (-4864259758429561977755523/1286500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1086974652375369655052764685920116929627891100936246230977888063815652693996181758637016671649953974244358455648234310848623165357655502380666105486701943025305545964912256574570841999451984417809190710763699539775742401523155980426512199162896661 (-4873821163900061871210279/1286500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1672724322524121080248795644415293088946328622732051671279896543844320038664447157419918436746079855634576435231381440318162634530309928764421417231308738833907599890048242346338758798829498802921475746511342829090169867534476385060314150621962530 (-1217518117119400141169511/321625000000000000000000:ℚ) true))

private theorem packedTree53OK : packedTree53.checkList model ((((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 false true).bisect 0 true false).bisect 2 true false).bisect 1 false true).bisect 2 false true).bisect 0 true true)=true := by
  decide +kernel

private def packedTree54 : ClippedChartTree 524 41 4 :=
  .split 0 true packedTree52 packedTree53

private theorem packedTree54OK : packedTree54.checkList model (((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 false true).bisect 0 true false).bisect 2 true false).bisect 1 false true).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree52OK,packedTree53OK⟩

private def packedTree55 : ClippedChartTree 524 41 4 :=
  .split 2 false packedTree51 packedTree54

private theorem packedTree55OK : packedTree55.checkList model ((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 false true).bisect 0 true false).bisect 2 true false).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree51OK,packedTree54OK⟩

private def packedTree56 : ClippedChartTree 524 41 4 :=
  .split 1 false packedTree46 packedTree55

private theorem packedTree56OK : packedTree56.checkList model (((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 false true).bisect 0 true false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree46OK,packedTree55OK⟩

private def packedTree57 : ClippedChartTree 524 41 4 :=
  .leaf (decodeClippedLeaf 16 724361906486488925612529698768307108186816144376426522079212680309501448803093052900438722220720002821337914637301191690287501978939920828698137706372792083686228388780778380705112421796801992239933100718209002278305862290368730845866874990030978 (-37941935531340355374033/10050781250000000000000:ℚ) true)

private theorem packedTree57OK : packedTree57.checkList model ((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 false true).bisect 0 true false).bisect 2 true true).bisect 1 false false)=true := by
  decide +kernel

private def packedTree58 : ClippedChartTree 524 41 4 :=
  .split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 1931258531635592352093388579091009662658354580422187712028563722805797354256045474059945561193423122360201019327226863788044200993029242801054750734314060884424928637329711080754827725090620345388443825803198172776817948037964735249040029056143490 (-1205759279249173311986931/321625000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1083203395321879795954048960066951576205992904904779014296085183927182274512916414771035288804214566290468737673577234087958294179410637876778150518431395871071092827904747931063307659635155695433003177331061848984361039746224688649889490677645442 (-1212871443427324863876279/321625000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1335036223881375489731822801276452408980385894886686270247355599259418407879408251847848608030506025303706781505652215548617099863107664271836073146823994330635425087971025611621598831762519137166647969956072534580693294044704985614225315982143618 (-2424393106665262440518049/643250000000000000000000:ℚ) true))

private theorem packedTree58OK : packedTree58.checkList model (((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 false true).bisect 0 true false).bisect 2 true true).bisect 1 false true).bisect 0 true false)=true := by
  decide +kernel

private def packedTree59 : ClippedChartTree 524 41 4 :=
  .split 0 false
  (.leaf (decodeClippedLeaf 16 1931150124307195279207163318580725683098873721491753628945076999905025637001020675792080016389838798282874193459690937828278147087079435491814577918939056022723844699183559121049968146089461748979881420934798815115035274929305162345830163943760147 (-4812242136624565259013363/1286500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1000824010090287065031581332295816449427522765598897136450472520564106740863991400597317530732337031212987256614567669348676942201668073145218600635618901879846774746576816054101665551873475404284999963323906732950945074755700446037300251617923348 (-606167270673969280299111/160812500000000000000000:ℚ) true))

private theorem packedTree59OK : packedTree59.checkList model (((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 false true).bisect 0 true false).bisect 2 true true).bisect 1 false true).bisect 0 true true)=true := by
  decide +kernel

private def packedTree60 : ClippedChartTree 524 41 4 :=
  .split 0 true packedTree58 packedTree59

private theorem packedTree60OK : packedTree60.checkList model ((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 false true).bisect 0 true false).bisect 2 true true).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree58OK,packedTree59OK⟩

private def packedTree61 : ClippedChartTree 524 41 4 :=
  .split 1 false packedTree57 packedTree60

private theorem packedTree61OK : packedTree61.checkList model (((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 false true).bisect 0 true false).bisect 2 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree57OK,packedTree60OK⟩

private def packedTree62 : ClippedChartTree 524 41 4 :=
  .split 2 true packedTree56 packedTree61

private theorem packedTree62OK : packedTree62.checkList model ((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 false true).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree56OK,packedTree61OK⟩

private def packedTree63 : ClippedChartTree 524 41 4 :=
  .leaf (decodeClippedLeaf 16 1651767091771687671352751871681468622725546310103330455241210039711564589320295917282974641797484460990203610393820959963476390938036151261249063134453706961785088650116122372851397676415195520954418881740167838970706363003316543379670361924587790 (-4865079277648251100010259/1286500000000000000000000:ℚ) true)

private theorem packedTree63OK : packedTree63.checkList model (((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 false true).bisect 0 true true).bisect 1 false false)=true := by
  decide +kernel

private def packedTree64 : ClippedChartTree 524 41 4 :=
  .split 0 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 912362093349339229694662488268701641665828479277224057928679885184562657186862659160868301330398899584019237706702832638310877089534699796053637596304219022406171145277275315573528078714466714518487774576751740176776000000078479499656434835001474 (-4872122872145657608111443/1286500000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2678126496836490249051098135338553131750035371488094943185585774247570054629215272989879526709701176549321808481341406815780650373474825160037229196481536292477309228957574184656308255021292537507573047209351246662415356765283410152140172431347999 (-962899635736428334206969/257300000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 182992378507680762129422764302805408092110994545928779767422758021749500189572802362262420467299342910858469757973111844375509645572788704449220541731560464501599718451138089893549597088534049023630330664204503750751197997559134718996014204518688 (-4848231354428879398474557/1286500000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 932568000366161749705927394325764260875410819046697944907116699059150403445747015563580800642536054807633728452156759506030951696134196138259114164721884017454930489285223219589423168818929629488455073180872073014656137530611103600465229104697629 (-2438003570111762977382421/643250000000000000000000:ℚ) true))

private theorem packedTree64OK : packedTree64.checkList model (((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 false true).bisect 0 true true).bisect 1 false true).bisect 2 true false).bisect 2 false false)=true := by
  decide +kernel

private def packedTree65 : ClippedChartTree 524 41 4 :=
  .split 1 true
  (.split 0 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 506613284873943121586220845560895090845753130254392867903061242947182757485203301571904558562096878714248617026111131727852115544728899908130694910750948946138665197398712823967129118759097076015527519797543151490109102388270680999990745051844895 (-4858912500663133675176273/1286500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1290373055755073136651308805023778257300805822034958046281693034095610200085336168788810400227367299709497927261255709995742226836176934184582795702387998105632028261191319737305677322586612542154703384763763746202748924637728881398972924043100448 (-151698787456579813191447/40203125000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1780576877329746168721610040687811496397930512406917716216359670993392206185959164427399580719113413284970705131034629184388220774406689693802809646956828296043186794294529038825478771517377531001104227538946442253680410367582231760735080374227229 (-4838937071380763206732353/1286500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1110777015489200941058904526224709693422443998788215825966410962569965132915091132402784577810938316800347340840406654998507659619638408015224427470416567024943165294011183531066228539100103954721564102467498145281991321468453232976870830914818318 (-4871993859503177885561931/1286500000000000000000000:ℚ) true))

private theorem packedTree65OK : packedTree65.checkList model (((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 false true).bisect 0 true true).bisect 1 false true).bisect 2 true false).bisect 2 false true)=true := by
  decide +kernel

private def packedTree66 : ClippedChartTree 524 41 4 :=
  .split 2 false packedTree64 packedTree65

private theorem packedTree66OK : packedTree66.checkList model ((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 false true).bisect 0 true true).bisect 1 false true).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree64OK,packedTree65OK⟩

private def packedTree67 : ClippedChartTree 524 41 4 :=
  .leaf (decodeClippedLeaf 11 1924001809257700935122009300278000733174113182427539055609247831919708536570101659649686798912678052876581863938048943057620231941361120989704526938005302501418247016718 (-2430567033000192280646079/643250000000000000000000:ℚ) true)

private theorem packedTree67OK : packedTree67.checkList model ((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 false true).bisect 0 true true).bisect 1 false true).bisect 2 true true)=true := by
  decide +kernel

private def packedTree68 : ClippedChartTree 524 41 4 :=
  .split 2 true packedTree66 packedTree67

private theorem packedTree68OK : packedTree68.checkList model (((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 false true).bisect 0 true true).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree66OK,packedTree67OK⟩

private def packedTree69 : ClippedChartTree 524 41 4 :=
  .split 1 false packedTree63 packedTree68

private theorem packedTree69OK : packedTree69.checkList model ((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 false true).bisect 0 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree63OK,packedTree68OK⟩

private def packedTree70 : ClippedChartTree 524 41 4 :=
  .split 0 true packedTree62 packedTree69

private theorem packedTree70OK : packedTree70.checkList model (((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree62OK,packedTree69OK⟩

private def packedTree71 : ClippedChartTree 524 41 4 :=
  .split 0 false packedTree45 packedTree70

private theorem packedTree71OK : packedTree71.checkList model ((tailRatioRanges (1:ℚ)).bisect 1 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree45OK,packedTree70OK⟩

private def packedTree72 : ClippedChartTree 524 41 4 :=
  .split 1 true packedTree44 packedTree71

private theorem packedTree72OK : packedTree72.checkList model (tailRatioRanges (1:ℚ))=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree44OK,packedTree71OK⟩

private theorem tree_checked : tree.check model (tailRatioRanges (1:ℚ))=true := by
  rw [show tree=packedTree72 from rfl]
  apply ClippedChartTree.check_of_checkList
  exact packedTree72OK

private theorem numeric310Collision37S2Grouped4Support16Fast (p : ℝ) (hL : (249/80 : ℝ)≤p) (hU : p≤(25/8 : ℝ)) (X : Matrix3)
    (chart : ChartFacts model.core.parameters p X model.core.orders model.core.signs)
    (mainPos : ∀ i,0<signedPair X model.core.signs i (model.core.orders i 0))
    (bank : ∀ j,(model.bank j).eval (chartPoint p X)≤(model.bank j).bound)
    (ranges : (tailRatioRanges (1:ℚ)).Contains X model.core.orders model.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(249/80 : ℝ) by norm_num).trans_le hL
  have hCore : ChartReplayFacts model.core p (249/80:ℚ) (25/8:ℚ) (25/17:ℚ) supportGrid310SharedP25D8N128 X := by
    refine ⟨chart,pPositive,by norm_num,by norm_num,(by simpa using hL),(by simpa using hU),by norm_num,by norm_num,
      by norm_num,by decide,supportGridValid310SharedP25D8N128,support_checked,(fun j => Fin.elim0 j),mainPos,?_⟩
    simp only [model,asRow,Row.eval]
    simp
  exact tree.sound ⟨hCore,cap_checked,bank⟩ ranges tree_checked




private theorem physical310Collision37S2Grouped4Support16Fast (p K : ℝ) (hL : (249/80 : ℝ)≤p) (hU : p≤(25/8 : ℝ)) (X : Matrix3)
    (ordered : OrderedChart p (model.core.parameters.k:ℝ) (model.core.parameters.A:ℝ)
      (model.core.parameters.d:ℝ) X model.core.orders model.core.signs) (failure : tripleDeficit p K X<0) (cut : SmallRowCutAt p K) : False := by
  have hA : (model.core.parameters.A:ℝ)≤3*(401523/500000) := by
    change (((3084356037/1286500000:ℚ):ℚ):ℝ)≤3*(401523/500000)
    norm_num
  have hk : (1:ℝ)<model.core.parameters.k := by
    change (1:ℝ)<(((291254637/257300000:ℚ):ℚ):ℝ)
    norm_num
  have hd : (0:ℝ)<model.core.parameters.d := by
    change (0:ℝ)<(((877/1250:ℚ):ℚ):ℝ)
    norm_num
  have firstEq : (1:ℝ)+(model.core.parameters.firstTail:ℝ)=(12494430466437/10000000000000 : ℝ) := by
    change (1:ℝ)+(((2494430466437/10000000000000:ℚ):ℚ):ℝ)=(12494430466437/10000000000000 : ℝ)
    norm_num
  have secondEq : (1:ℝ)+(model.core.parameters.firstTail:ℝ)+(model.core.parameters.secondTail:ℝ)=(14232853180157/10000000000000 : ℝ) := by
    change (1:ℝ)+(((2494430466437/10000000000000:ℚ):ℚ):ℝ)+(((43460567843/250000000000:ℚ):ℚ):ℝ)=(14232853180157/10000000000000 : ℝ)
    norm_num
  have chart := chartFacts_of_triangle_powers (a := (249/80 : ℝ)) (by norm_num) hL hk hd
    (hA.trans_lt (by norm_num)) (by rw [firstEq]; norm_num) (by rw [secondEq]; norm_num)
    (by rw [firstEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(12494430466437/10000000000000:ℚ)) (y:=(2:ℚ)) (p:=(249/80:ℚ)) ⟨12494430466437, 10000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    (by rw [secondEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(14232853180157/10000000000000:ℚ)) (y:=(3:ℚ)) (p:=(249/80:ℚ)) ⟨14232853180157, 10000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)) ordered
  obtain ⟨mainPos,small⟩ := ordered_chart_small_row_bank chart hk hd hA failure cut
  apply numeric310Collision37S2Grouped4Support16Fast p hL hU X chart mainPos ?_ (RatioRanges.start_contains chart)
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
  (∀ (p K : ℝ) (hL : (249/80 : ℝ)≤p) (hU : p≤(25/8 : ℝ)) (X : Matrix3)
    (ordered : OrderedChart p (((⟨(291254637/257300000:ℚ),(3084356037/1286500000:ℚ),(877/1250:ℚ),(2494430466437/10000000000000:ℚ),(43460567843/250000000000:ℚ)⟩ : ChartParameters)).k:ℝ) (((⟨(291254637/257300000:ℚ),(3084356037/1286500000:ℚ),(877/1250:ℚ),(2494430466437/10000000000000:ℚ),(43460567843/250000000000:ℚ)⟩ : ChartParameters)).A:ℝ)
      (((⟨(291254637/257300000:ℚ),(3084356037/1286500000:ℚ),(877/1250:ℚ),(2494430466437/10000000000000:ℚ),(43460567843/250000000000:ℚ)⟩ : ChartParameters)).d:ℝ) X (![![0,1,2],![0,1,2],![2,1,0]] : Fin 3 → Fin 3 → Fin 3) (![![true,true,true],![true,true,true],![true,true,false]] : Fin 3 → Fin 3 → Bool)) (failure : tripleDeficit p K X<0) (cut : SmallRowCutAt p K),
False) :=
  @HlawkaSchatten.MiddlePrimal.physical310Collision37S2Grouped4Support16Fast

#print axioms solution
