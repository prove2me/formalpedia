-- Prove2me | solution 1 for Hlawka310.signed_cases_Tail330G0S5Tbjc_Tail330G0S5Tbjdl
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-12-02T17:44:41.622976+00:00
-- url     : https://prove2.me/submissions/9dbb6d63-778d-40b1-83d0-63e00942dad6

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

private def gridExponents310SharedP100211D32000N64 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10230390978102, 10230390978105), (10462450851236, 10462450851239), (10696166146869, 10696166146872),
  (10931523701419, 10931523701422), (11168510648712, 11168510648715), (11407114409036, 11407114409039), (11647322678743, 11647322678746),
  (11889123420380, 11889123420383), (12132504853299, 12132504853302), (12377455444720, 12377455444723), (12623963901229, 12623963901232),
  (12872019160674, 12872019160677), (13121610384436, 13121610384439), (13372726950062, 13372726950065), (13625358444230, 13625358444233),
  (13879494656021, 13879494656024), (14135125570506, 14135125570509), (14392241362596, 14392241362599), (14650832391172, 14650832391175),
  (14910889193451, 14910889193454), (15172402479604, 15172402479607), (15435363127588, 15435363127591), (15699762178197, 15699762178200),
  (15965590830307, 15965590830310), (16232840436323, 16232840436326), (16501502497797, 16501502497800), (16771568661222, 16771568661225),
  (17043030713995, 17043030713998), (17315880580525, 17315880580528), (17590110318498, 17590110318501), (17865712115279, 17865712115282),
  (18142678284448, 18142678284451), (18421001262461, 18421001262464), (18700673605443, 18700673605446), (18981687986084, 18981687986087),
  (19264037190654, 19264037190657), (19547714116120, 19547714116123), (19832711767369, 19832711767372), (20119023254519, 20119023254522),
  (20406641790331, 20406641790334), (20695560687705, 20695560687708), (20985773357257, 20985773357260), (21277273304985, 21277273304988),
  (21570054130008, 21570054130011), (21864109522374, 21864109522377), (22159433260949, 22159433260952), (22456019211367, 22456019211370),
  (22753861324047, 22753861324050), (23052953632274, 23052953632277), (23353290250338, 23353290250341), (23654865371732, 23654865371735),
  (23957673267408, 23957673267411), (24261708284078, 24261708284081), (24566964842576, 24566964842579), (24873437436267, 24873437436270),
  (25181120629493, 25181120629496), (25490009056082, 25490009056085), (25800097417888, 25800097417891), (26111380483374, 26111380483377),
  (26423853086245, 26423853086248), (26737510124110, 26737510124113), (27052346557186, 27052346557189), (27368357407036, 27368357407039),
  (27685537755350, 27685537755353)
]

private def supportGrid310SharedP100211D32000N64 : PowerGrid 64 := ⟨fun i => gridExponents310SharedP100211D32000N64[i.val]!⟩

private theorem supportGridValid310SharedP100211D32000N64 : supportGrid310SharedP100211D32000N64.Valid (100211/68211:ℚ) (100211/68211:ℚ) := by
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

private def supportWords_packet0 : Array ℕ := #[1079998294706320281404935219327272980892060246812590700645508619841336808234257718683293736291338505505446393633236321041176844840943005069800695934155296459638589852754451411981051314002057301522153723583482660191067980578446675738249461090326782634697361068508158493813166960951533514661365720620056121265828845474318703534627524444286612260251714924641752426651526787478020657862837887170502300450469664478424261,
  985604706592848742977373866965480731616444985117938638675744889722787009627057631640176897716367121019510909475918751670175735431912453174327405644224375337787040695755443237618968612168279794873555057914894746919200472025780372702035278475375198624613162289522368948927956581715049260209948393870495954490796405067446624455089459216377573303091701792055995544511815481786675658205031682203703237277469084633622238,
  579409876056552954974793141929114529798203923868159004520971802940317280121130685968611928344641084577851041868449967248733084648367764779736039300315113882952692910218378674051854402240253981444185039815314700142703210518050035101670754328684586775477701877853107735137203305070260525488122638733981938905403054363803542077979271208748633857744919812859166314828255494644048030973737346376870057100896722205592359,
  981493488789109727415000731521724513893581981365372218337923808524072237121617272712009368574021895414846334630860814867500759287988152077514135949596094227901076505932252150337955706248463290327004852883767917182554355790751384269468436617355839218648194349390550505832352361258411661032198896446292176618732307996809295701233678381272492779466651917689567161240019770853361958634107004118344610141160437645842967,
  633632331104117899348297111903319245000494276004490717527972390054190548156588102141461816350627252886592623768272949741299235792346523585320866834394751690617675471140060860533756367564658127396958368209511920447484571122034179475565139515197032011553961737952723722565088989002388667445715713299344990222398839368896250092265424010282349198439418808397556099048648498384062156470550704675854711443307760944896105,
  1127808166117831685672822248169772375022085223921096986811272330625459896567504069266191826618889055824458553199025321295136769596862261654976022747107924527911068883801520295558044608066979462021646719754539775216539820184328863457872692773022360293699260361395439101452701908791152355231524193933303890867564897013954734537544886064595516212249666245042558022313848363323528321617925187299865926024619987060496383,
  666677342513315541761080870901360245944060355268947994847533434811351067203360775233896724009064874577777844092064676047977783817442938227526751553958374603335316091504116851563841742515951144436748070976446360442970555335500242474205565468480198095206745438673246494204100521599176319395239838961189289076392833382456462354609970141079970040368843349175665785863271442752840094800830654332507717270882276136704819,
  863829498994153248870250788206085883825028259067337702468652358908551712240282213108116115472327439278203218525938128052111693571080251679274762605834238212929212231709879962119213136471063762180800856139588466439086141060515142644873971478881206473627670254656675389617052808142947476867158486727547474864800748572812362784847878563581350107376815060536098878271788957266124922596658553793527481920548879895221511,
  851380001326618207493196375259791137883289174313180551312278724433236627948771947060917164390041256852672224113315865688225417083874069388492217380423286830937709251187448502840275261956713193860532663652286780932205883050886431526814192803418625641322650948922528480659398680539525943552045082447164745300763796153477866431883505579740606581920657084875390825791628719570735028074307614025513686618512453068088619,
  901752783866340042326483370023789916090442210992737799576990889852641192588937515490607386468484510083623603101878727858069308377270033372045776125407121362056549127515824620703002522646726116196489843477962941530823010560838223355691348630342242668480276935293529394294995046614351391649429989819736998641112975032871420394206548403834311938517173982545876708041066165587086525581294927196476299032917159097571879,
  834392237924322758017474907857715776194567435381617362955813146036761263219306322613557979270910150962511847913023252400627632506686272903946953333849830932126195002741210022969452835565784976269557929798323344362254675682099993953821693257850646866327341224113741896404167307528354704632508350367866668393020470791017114361720143892009143893496061238645934096305952797107325052484576460172138069793503429411635586,
  1090712967017125547556052169250069221003685582205784718211454420294410625908868380601673736514491608213493771012162585302961413585756703489823610854874265756347024658500842287787241147191035414631939423704950144188234375459487571466368684310166526164844892795938976291308840281732364092097055435304173929192192628863992894752287035546179541133949928603334284111347687854008013508372715126534443108806046282326974070,
  465745497223916318371707639739814248534361160044373957069534904455441217322381505540763589545004032385552580121163249930031141707649344877103646230736605595968781000123872332851775573196875470109711179074610139728263218262724702833482320905440678535010800087057538681655368622867364252557400343003935421961469054383123924178350641972288780434955440927856542948281845667170295757510723826242962798113473320672255587,
  355323229148668684436573145306520430644952906897675884490024176344316025903660661573705000074158491616822738453054680118316538410724525286067235139823100228455559472907314430042266365221203749032313277736467130446664721667183222861347866094291707917017417502389487714727242163952116938988917488489955266281342005917865512096192708237803865938441481270534200792549788080003104071596157610571493952457467990611618932,
  662311820744694166548096558700091653890740320389628751233789745921309444066631775032328203400712087782306677412591761678699666001105510628954930045206034365729507069127457727871303353517878808601875404832988110384716290375655785121246320027539719015338249466636529585747501110024689069184679997430413808030321927870183280986888804651946623905495680927309666214848852144478366769814627060521688625530068443417212966,
  644375178721588740534009983551084632091384615703286226760132080018844860232953761258517119390717525527074903640726145068350545964612776892671972809653440014272402941561932667151761950260199869150498305713492957347682300750787617117142327638030701331247920853587189378087897407273636155773228851693531689549379297673179647848630243349526079756792377346834269529337629167111733283790805134284630661988171178512459099,
  18210281336176828966277256529717526491341340170135648643331935012377619774318801873102554246913749179761464611316963868306499563460241849922713422358667819443775753324182737820417731758181126305696463524643570049203300487716417571320098777010161057729589250201258532666991811404589902186531740616333224358352626]

private def model_packet0 : ClippedChartReplay 64 268 18 4 where
  core := ⟨⟨(8006942047/7046300000:ℚ),(924517999917/387546500000:ℚ),(877/1250:ℚ),(1241486633507/5000000000000:ℚ),(1729199630963/10000000000000:ℚ)⟩,![![0,1,2],![1,0,2],![2,0,1]],![![true,true,true],![true,true,false],![true,true,true]],
    (fun j => decodeChartSupport supportGrid310SharedP100211D32000N64 (by decide) (100211/68211:ℚ) supportWords_packet0[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(4111740683507/5000000000000:ℚ),(42594919/100000000:ℚ),(1554967/100000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(80000000027/80000000000:ℚ),(3532273/50000000:ℚ),(3532273/50000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(4111740683507/5000000000000:ℚ),(42594919/100000000:ℚ),(6586391/100000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(249519287773/312500000000:ℚ),(21170389/50000000:ℚ),(2323563/20000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(273472637773/312500000000:ℚ),(16021029/50000000:ℚ),(6586391/100000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(531930466171/625000000000:ℚ),(31815373/100000000:ℚ),(2323563/20000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(3584097594969/5000000000000:ℚ),(53147781/100000000:ℚ),(5659821/100000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(6972738138447/10000000000000:ℚ),(26433091/50000000:ℚ),(9991361/100000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(70008995227/80000000000:ℚ),(16021029/50000000:ℚ),(1554967/100000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(7168195176917/10000000000000:ℚ),(53147781/100000000:ℚ),(664141/50000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3574071782469/5000000000000:ℚ),(15094459/50000000:ℚ),(10124787/25000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(2909392332469/5000000000000:ℚ),(25404689/50000000:ℚ),(9038909/25000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3316316031201/5000000000000:ℚ),(10124787/25000000:ℚ),(10124787/25000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(4111740683507/5000000000000:ℚ),(6586391/100000000:ℚ),(42594919/100000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(3574071782469/5000000000000:ℚ),(10124787/25000000:ℚ),(15094459/50000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(3/4:ℚ),(1:ℚ)⟩,⟨(2909392332469/5000000000000:ℚ),(9038909/25000000:ℚ),(25404689/50000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(3831827532469/5000000000000:ℚ),(15094459/50000000:ℚ),(15094459/50000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(3151726257469/5000000000000:ℚ),(25404689/50000000:ℚ),(26462279/100000000:ℚ)⟩⟩]
  capPower := ![![⟨(1145957146429/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(1145957146429/10000000000000:ℚ),(26264355629/2000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(26264355629/2000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1145957146429/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1145957146429/10000000000000:ℚ),(1145957146429/10000000000000:ℚ)⟩,⟨(1145957146429/10000000000000:ℚ),(1145957146429/10000000000000:ℚ)⟩,⟨(1145957146429/10000000000000:ℚ),(1145957146429/10000000000000:ℚ)⟩],![⟨(1145957146429/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1145957146429/10000000000000:ℚ),(1145957146429/10000000000000:ℚ)⟩,⟨(1145957146429/10000000000000:ℚ),(1145957146429/10000000000000:ℚ)⟩,⟨(1145957146429/10000000000000:ℚ),(1145957146429/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1145957146429/10000000000000:ℚ)⟩],![⟨(1145957146429/10000000000000:ℚ),(26264355629/2000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(26264355629/2000000000000:ℚ)⟩,⟨(1145957146429/10000000000000:ℚ),(1145957146429/10000000000000:ℚ)⟩,⟨(1145957146429/10000000000000:ℚ),(1145957146429/10000000000000:ℚ)⟩,⟨(1145957146429/10000000000000:ℚ),(1145957146429/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1145957146429/10000000000000:ℚ)⟩],![⟨(1145957146429/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1017324736833/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1145957146429/10000000000000:ℚ),(1145957146429/10000000000000:ℚ)⟩,⟨(1145957146429/10000000000000:ℚ),(1145957146429/10000000000000:ℚ)⟩,⟨(1145957146429/10000000000000:ℚ),(1145957146429/10000000000000:ℚ)⟩,⟨(1017324736833/2500000000000:ℚ),(1145957146429/10000000000000:ℚ)⟩],![⟨(1145957146429/10000000000000:ℚ),(26264355629/2000000000000:ℚ)⟩,⟨(1017324736833/2500000000000:ℚ),(26264355629/2000000000000:ℚ)⟩,⟨(1145957146429/10000000000000:ℚ),(1145957146429/10000000000000:ℚ)⟩,⟨(1145957146429/10000000000000:ℚ),(1145957146429/10000000000000:ℚ)⟩,⟨(1145957146429/10000000000000:ℚ),(1145957146429/10000000000000:ℚ)⟩,⟨(1017324736833/2500000000000:ℚ),(1145957146429/10000000000000:ℚ)⟩],![⟨(1017324736833/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(1017324736833/2500000000000:ℚ),(1145957146429/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1145957146429/10000000000000:ℚ)⟩],![⟨(1017324736833/2500000000000:ℚ),(26264355629/2000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(26264355629/2000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(1017324736833/2500000000000:ℚ),(1145957146429/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1145957146429/10000000000000:ℚ)⟩],![⟨(1145957146429/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1017324736833/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(1145957146429/10000000000000:ℚ),(26264355629/2000000000000:ℚ)⟩,⟨(1017324736833/2500000000000:ℚ),(26264355629/2000000000000:ℚ)⟩],![⟨(1017324736833/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(1017324736833/2500000000000:ℚ),(26264355629/2000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(26264355629/2000000000000:ℚ)⟩],![⟨(1145957146429/10000000000000:ℚ),(1145957146429/10000000000000:ℚ)⟩,⟨(1017324736833/2500000000000:ℚ),(1145957146429/10000000000000:ℚ)⟩,⟨(1145957146429/10000000000000:ℚ),(1145957146429/10000000000000:ℚ)⟩,⟨(1017324736833/2500000000000:ℚ),(1017324736833/2500000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1017324736833/2500000000000:ℚ),(1145957146429/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1145957146429/10000000000000:ℚ)⟩,⟨(1017324736833/2500000000000:ℚ),(1017324736833/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1145957146429/10000000000000:ℚ),(1145957146429/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1145957146429/10000000000000:ℚ)⟩,⟨(1145957146429/10000000000000:ℚ),(1145957146429/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1145957146429/10000000000000:ℚ),(1145957146429/10000000000000:ℚ)⟩,⟨(1145957146429/10000000000000:ℚ),(1145957146429/10000000000000:ℚ)⟩,⟨(1145957146429/10000000000000:ℚ),(1145957146429/10000000000000:ℚ)⟩,⟨(1145957146429/10000000000000:ℚ),(1145957146429/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1145957146429/10000000000000:ℚ),(1145957146429/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1145957146429/10000000000000:ℚ)⟩,⟨(1145957146429/10000000000000:ℚ),(1145957146429/10000000000000:ℚ)⟩,⟨(1017324736833/2500000000000:ℚ),(1017324736833/2500000000000:ℚ)⟩,⟨(1017324736833/2500000000000:ℚ),(1017324736833/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1017324736833/2500000000000:ℚ)⟩],![⟨(1017324736833/2500000000000:ℚ),(1017324736833/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1017324736833/2500000000000:ℚ)⟩,⟨(1017324736833/2500000000000:ℚ),(1017324736833/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1145957146429/10000000000000:ℚ),(1145957146429/10000000000000:ℚ)⟩,⟨(1017324736833/2500000000000:ℚ),(1145957146429/10000000000000:ℚ)⟩,⟨(1145957146429/10000000000000:ℚ),(1145957146429/10000000000000:ℚ)⟩,⟨(1017324736833/2500000000000:ℚ),(1017324736833/2500000000000:ℚ)⟩,⟨(1017324736833/2500000000000:ℚ),(1017324736833/2500000000000:ℚ)⟩,⟨(1017324736833/2500000000000:ℚ),(1017324736833/2500000000000:ℚ)⟩],![⟨(1017324736833/2500000000000:ℚ),(1145957146429/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1145957146429/10000000000000:ℚ)⟩,⟨(1017324736833/2500000000000:ℚ),(1017324736833/2500000000000:ℚ)⟩,⟨(1017324736833/2500000000000:ℚ),(1017324736833/2500000000000:ℚ)⟩,⟨(1017324736833/2500000000000:ℚ),(1017324736833/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1017324736833/2500000000000:ℚ)⟩]]
  bank := ![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(3/100:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(3/100:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(3/100:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(1/4:ℚ),(-1:ℚ),(0:ℚ),(1/4:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)]

private def tree_packet0 : ClippedChartTree 268 18 4 :=
  .split 1 true
  (.split 2 true
  (.split 1 false
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3286740970804107320378127916611178240278377681563942217680493244552574767334228636502560992123835856079235293478027324704504272581899903620191842457134861854038020524881993945610221357243457223773172866622609436494185003471672119737992063157862531 (-5334838910398939591864347/1409260000000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3284988168603926696738207243489721939248209475078040510630468003886236638938377961684654323618968548736833708688754015551896410016698880578700458684264041262178660176478394210182245119886640429774984839546911810882568149417900991132036030176333955 (-133299846616549995986266311/35231500000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3269403560246129188916902637379485270198448140538247329489022688999737819097718054831571767539959660784702297538892250759245445368958952473185712369917895326532825267020909585691254794731046777373062743779908031124803500938815254036750112631963909 (-66333723330629753529117033/17615750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2631461778315343804406040583392617354879817216399921280227765069235584985946658658310294421306624291424014324182194293321781946791277603374377747483107948843334245826180723475193710702041440366766755947166036104135215150539241291741066895618564359 (-133218606895964780555450409/35231500000000000000000000:ℚ) true)))))
  (.split 0 true
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2834128184782519766150169796986112849785848060048047643389808345868748832623324087584815212321169960916855959843563696968488690447540169281460967470507058377083283728227481984545384591217145764359494268324489149485038223163048457626117694025642248 (-11813264889268303042001361/3100372000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1954149095869590414126050195025578759864935381960969362070588862362925040501864513802937980416774777106478984601845746197173831299169737130125596365314869134636841053226260625916599865010080164671682774522223607091193485680508277301263744417304707 (-1465452197435732561563150101/387546500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1315253397170932512937202599413680951273052726082054192360074501938900496197840999027315706413957243586156811617398491044662340736800529942014403158023496595388060172389372579578502252195906493680556166689051113719758901470795330121397605376237833 (-1464514062078826367572090041/387546500000000000000000000:ℚ) true))))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2343161162071526372481781025167310722732778337696636042788035999075921628778530328907493509443850610403167526741339448569680599044207938070065927585947308543401326722660418232840326354140385705766055330887678018454395135975034856246809546622206216 (-184950408683955506089444941/48443312500000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1901648249809928101491057885365228394271070767803735533441403069262094843674922910271993051712936686285769257164656504038212909832552360658611480805522801570137982528910753429557204674500224433793764710364564829167376492831087890849118513274581257 (-1469429724220188258252635181/387546500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1005590468297884002825830329573545898309585645374490790702477942398843555163963181371234080045522785659292288830310619971310650102322250936353084684993342561957038228865232127597538226846639455917805099025911779263981288292914272279571067679723785 (-73356553563042157536409353/19377325000000000000000000:ℚ) true)))))
  (.split 0 false
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2756056388968430277961028430544688768159434871453619374253355110787932373028466929154875401075644853778988122276291495635758579529239787903547111849484222906009688429795121479447028602943752420491644675134138112622103797985522540049029992529502469 (-23098775099011341330128157/6055414062500000000000000:ℚ) true))
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 1968690785094994846985487025173181164514810241126986753731199977202013716137746260878979987093645859762127684994534000842339706577309745718667452916396471670711160141870968582738130162337550786242636522351806324355984010666623766552829201483837701 (-738110185954489779710875767/193773250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1951278333327716069373875012940933223916270171501799896545398720530498008963427197878631915303724761306117774082791099470345451244003699849539782608499517399958620188525852950003786498262327991350076471128790835909736743515118093751451298296594693 (-4199148098951297878260231/1100984375000000000000000:ℚ) true))))
  (.split 1 false
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 2148867854259126154287034231915308518281261156810351928273638532821224631267350416079909454291447539484615362481529753265411681442392075727213828549058810892366933755873189181846963710314642298244195331674974256845050793329995809634257468361863431 (-134068373655520365641781081/35231500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1786058844742309064956393270201274300169860164528055826212310934977071169606360414940916556596905508309609358708051899806822250587494903518060525366721613402443804745901492829923096654102151097132329052134593296118986813162578487593551857256321287 (-92367128502111949192146963/24221656250000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 964890262640017501610689708353818419864746289371336438658959460701968680061991050806814849527515338340459247545413787952175256650269100085234228205811636203818671070328613732571494351182039131993936384944804977327952269816470706484320908661473543 (-737297003131582451901725169/193773250000000000000000000:ℚ) true))))))
  (.split 1 false
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2997937284127646542854289274096891601436441823596335801117818409062765611669993596391505502347278802492297882998430842313845296372655716592480859253091237325056597730360785296089099689627255630085488756863168730165152065175618682491943582842237186 (-1467193862712193492373244459/387546500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2773213606855132358274274347389242215339560033130209194333476962643431030210600766170134219381283750028943708086547577457721136769785342248350707791972022660595648196403780207996463319507913302713892531507004697072436331111239755670650128473010434 (-1477753060972030749273873393/387546500000000000000000000:ℚ) true)))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2351528530401398303921332896819601915736508277610129683805396639463794848395262958745817241110071096085126601284595486375723503622039550393471828241318790880698340909782410497607925497495896295568018960777753681754261234291720202116434551345332355 (-369480373838155111441338801/96886625000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2400774968666912872904626376530976801509489383687337990441636464143701303298989403331074513192803005492295709913773679335758570854395639781931203403205026079662432040662507946363569477161144567257701203863936422637742843310122128431875351691067521 (-182632317893002109569046067/48443312500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1460020757097196468210162059220842946571396370253486515169377311533377245372952107218086992896310642195115096305494298867220089267782459845965641393087215128056664709030797440300720944872275689494729007436310881623689825125823086437956131168989447 (-1477397043269376439350586221/387546500000000000000000000:ℚ) true))))))
  (.split 2 true
  (.split 1 false
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3275415634806106160468493899238209718030518594954982106226433788207506306813528222890257459993237343377192274699349299601183707347184695543730828222928868430498208785490804543921821799725467379737610888785900165249609072266164854837642720419860611 (-66455703706784103043839891/17615750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2717563426322503730686916628984311082093977134900599563709024149128811648338853560124390466128447074999273814588122011177007716777850718854046697334969821111258811739350710341195369959310809084083440428195975148733003621486460048788226902945997059 (-67256027031363925734564891/17615750000000000000000000:ℚ) true)))
  (.split 0 false
  (.split 1 false
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3280657084854319807040173315311472261785403535954142311062457070564097867044046478547710269223423331088389246681752173912908918107013748952581149512422440079328581283831313986914311412845971404989640424718290930155220405931663966490475667272954116 (-66562048125272173683290709/17615750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3118045467132385316420970327418974923445470009457293117077844148309508822747855976028675212886339049135686483008157421738494085440165115795565334261971054354402339684460866514254288797017208330630081979405478502937092391310508324321501000547172612 (-3352913105028805171416459/880787500000000000000000:ℚ) true)))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2393513787465751818336151355851849183501139783613177221477439315874681787127001053257896288700279411316497806455137993999150294975754756324842540157512629023091074127488021416984704224335908316410307164948846445445212069067184471846486374579618052 (-2095121103576125073989451/550492187500000000000000:ℚ) true))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 1989903379962663036866002327754994405642004921375522362526715674963955195015221959848698006558618486912885026944515054503679750784292073798601031796257646257236077408304844583528208067955325588440239145936548076552896888148044702473775724779724930 (-1180322722482909673633017/310037200000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1803725566653704882753234398182759438005223468634502483870169868353463778189254833579402960117042211629174241742856646719987940250798298626738906627021215691663244231051063060096600333833621037565567164795688380114182255167346495223389079029727493 (-13405699141200806558513829/3523150000000000000000000:ℚ) true)))))
  (.split 1 true
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 1775607878183750908311997795559757689748397305697960830556846776863358399599005844093464252142111811578619535646985538176811248232994911739864276078996369521484729948835857166973513162405631638034821943835860880985074989635530981043885257740529926 (-33572854796394990662677659/8807875000000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2206107679013780745983572812504603117613282738734684497367736045385523035839240476698962862884918327782242908922798950330912319880705042504510856740115313672315701508179001826704434690963167441277552935303474037856298069370124136051587809514209542 (-3690093388810321197331689/968866250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1625108265881308787803470932941829532694437216020635080398057255961671533313745516277511737019251813437622120865204086673752732081353146534829898062485933145410807340828705024166167466626025621380428190774799539155176238093959347941832234753913094 (-1476194334511212177639383097/387546500000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 2048560288018961469737825298499619130442036018307337992594172074822965594455025685191220760061282293165284015781845921879296410068037558405505087206341872697780865796807817938680352454222631234300380376734716739972869770533845835385344785638035718 (-13390803598027186794751431/3523150000000000000000000:ℚ) true)))))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2577372017347734743665379104316310982970060977523279208942374130185930151580383542111955765547364914544211736843690923636414782464393375995456268171302762675094227406430933428114175558421913834394935654607694694566979421485645485514457575307726979 (-739142784557954767431986199/193773250000000000000000000:ℚ) true))
  (.split 2 true
  (.split 0 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3018210522462082114631722081952141074800801201690262921072076113081065168170171794299628906141144602334702540875944022045343433949916995737532523878325445061510036151816456478921239058305164512412379507682599456342026727581703343597839569925271812 (-2938398741179934580433079/775093000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2387081054964013378079687017095650685847507513601501814120557544369080053092396189682154147252217174255921362804321614377844694812510779201937746435095129143879456476126263937608881648258384029110971672778502486761528857098160541032010069777817860 (-67103372322048629952177513/17615750000000000000000000:ℚ) true)))
  (.split 1 false
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2966691932231632793215868858196435085709056937532709047508735279802079545864592399523652905936948862383032926397428909845412149625561750999282717961154375051992689864237112315875029712343398237199377338343567571448694521167263578225716992096219265 (-366913109257233466892195367/96886625000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2298101846165890028283008786928870934331674041949455439475649545533897624926009921892178509922774893188521999456846996930742788805219956060226122541784650940113851086760891214696783443749016049272672413828875688646648562870122507322498159716507910 (-367854699526458149721077289/96886625000000000000000000:ℚ) true)))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 1852375165533613649249461626405426581259374269304026250981478330193218694646079890202063168749964237243703859244551994418355875126781323836650099833007968553861188038398111872378316412891557014666076841659195666241971428247800136610919985516257542 (-184128073967080155040369023/48443312500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1567024728925443788116348558522050831279804045643570395475687869601322669979192569531804843871179897713876331799109102103078129083769113947254468229800545131661351701013634797119682172349014238019213221735230623532564479952089413295528220844454150 (-734543683261184732410942953/193773250000000000000000000:ℚ) true)))))
  (.leaf (decodeClippedLeaf 16 1536916846522726591034165980773047819782380649855013089635108719697679632282421235589097655983959271303089102712432590736576888637668181452123400497272751908241972653263608952473042801588804007195475139208015535036027865431789557155679607902449922 (-1476866263733617305354097713/387546500000000000000000000:ℚ) true)))))

private theorem cap_checked_packet0 : ∀ j,ClippedCapPowers.Valid (model_packet0.capPower j) (model_packet0.caps j) (25003/8000:ℚ) := by
  decide +kernel

private def supportIndex_packet0 {n : ℕ} (start : ℕ) (bound : start+n≤268) (j : Fin n) :
    Fin 268 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le bound⟩

private theorem supportThrough32_packet0 : ∀ j : Fin 32,((model_packet0.core.support (supportIndex_packet0 0 (by decide) j)).witness).Valid supportGrid310SharedP100211D32000N64 (100211/68211:ℚ) := by
  have packed : ∀ j : Fin 32,((model_packet0.core.support (supportIndex_packet0 0 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem supportThrough64_packet0 : ∀ j : Fin 32,((model_packet0.core.support (supportIndex_packet0 32 (by decide) j)).witness).Valid supportGrid310SharedP100211D32000N64 (100211/68211:ℚ) := by
  have packed : ∀ j : Fin 32,((model_packet0.core.support (supportIndex_packet0 32 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem supportThrough96_packet0 : ∀ j : Fin 32,((model_packet0.core.support (supportIndex_packet0 64 (by decide) j)).witness).Valid supportGrid310SharedP100211D32000N64 (100211/68211:ℚ) := by
  have packed : ∀ j : Fin 32,((model_packet0.core.support (supportIndex_packet0 64 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem supportThrough128_packet0 : ∀ j : Fin 32,((model_packet0.core.support (supportIndex_packet0 96 (by decide) j)).witness).Valid supportGrid310SharedP100211D32000N64 (100211/68211:ℚ) := by
  have packed : ∀ j : Fin 32,((model_packet0.core.support (supportIndex_packet0 96 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem supportThrough160 : ∀ j : Fin 32,((model_packet0.core.support (supportIndex_packet0 128 (by decide) j)).witness).Valid supportGrid310SharedP100211D32000N64 (100211/68211:ℚ) := by
  have packed : ∀ j : Fin 32,((model_packet0.core.support (supportIndex_packet0 128 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem supportThrough192 : ∀ j : Fin 32,((model_packet0.core.support (supportIndex_packet0 160 (by decide) j)).witness).Valid supportGrid310SharedP100211D32000N64 (100211/68211:ℚ) := by
  have packed : ∀ j : Fin 32,((model_packet0.core.support (supportIndex_packet0 160 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem supportThrough224 : ∀ j : Fin 32,((model_packet0.core.support (supportIndex_packet0 192 (by decide) j)).witness).Valid supportGrid310SharedP100211D32000N64 (100211/68211:ℚ) := by
  have packed : ∀ j : Fin 32,((model_packet0.core.support (supportIndex_packet0 192 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem supportThrough256 : ∀ j : Fin 32,((model_packet0.core.support (supportIndex_packet0 224 (by decide) j)).witness).Valid supportGrid310SharedP100211D32000N64 (100211/68211:ℚ) := by
  have packed : ∀ j : Fin 32,((model_packet0.core.support (supportIndex_packet0 224 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem supportThrough268 : ∀ j : Fin 12,((model_packet0.core.support (supportIndex_packet0 256 (by decide) j)).witness).Valid supportGrid310SharedP100211D32000N64 (100211/68211:ℚ) := by
  have packed : ∀ j : Fin 12,((model_packet0.core.support (supportIndex_packet0 256 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem support_checked_packet0 : ∀ j,((model_packet0.core.support j).witness).Valid supportGrid310SharedP100211D32000N64 (100211/68211:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases h32 : j.val<32
  · let offset : Fin 32 := ⟨j.val-0,by omega⟩
    have atIndex : supportIndex_packet0 0 (by decide) offset=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have valid := supportThrough32_packet0 offset
    rwa [atIndex] at valid
  by_cases h64 : j.val<64
  · let offset : Fin 32 := ⟨j.val-32,by omega⟩
    have atIndex : supportIndex_packet0 32 (by decide) offset=j := by
      apply Fin.ext
      change 32+(j.val-32)=j.val
      omega
    have valid := supportThrough64_packet0 offset
    rwa [atIndex] at valid
  by_cases h96 : j.val<96
  · let offset : Fin 32 := ⟨j.val-64,by omega⟩
    have atIndex : supportIndex_packet0 64 (by decide) offset=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have valid := supportThrough96_packet0 offset
    rwa [atIndex] at valid
  by_cases h128 : j.val<128
  · let offset : Fin 32 := ⟨j.val-96,by omega⟩
    have atIndex : supportIndex_packet0 96 (by decide) offset=j := by
      apply Fin.ext
      change 96+(j.val-96)=j.val
      omega
    have valid := supportThrough128_packet0 offset
    rwa [atIndex] at valid
  by_cases h160 : j.val<160
  · let offset : Fin 32 := ⟨j.val-128,by omega⟩
    have atIndex : supportIndex_packet0 128 (by decide) offset=j := by
      apply Fin.ext
      change 128+(j.val-128)=j.val
      omega
    have valid := supportThrough160 offset
    rwa [atIndex] at valid
  by_cases h192 : j.val<192
  · let offset : Fin 32 := ⟨j.val-160,by omega⟩
    have atIndex : supportIndex_packet0 160 (by decide) offset=j := by
      apply Fin.ext
      change 160+(j.val-160)=j.val
      omega
    have valid := supportThrough192 offset
    rwa [atIndex] at valid
  by_cases h224 : j.val<224
  · let offset : Fin 32 := ⟨j.val-192,by omega⟩
    have atIndex : supportIndex_packet0 192 (by decide) offset=j := by
      apply Fin.ext
      change 192+(j.val-192)=j.val
      omega
    have valid := supportThrough224 offset
    rwa [atIndex] at valid
  by_cases h256 : j.val<256
  · let offset : Fin 32 := ⟨j.val-224,by omega⟩
    have atIndex : supportIndex_packet0 224 (by decide) offset=j := by
      apply Fin.ext
      change 224+(j.val-224)=j.val
      omega
    have valid := supportThrough256 offset
    rwa [atIndex] at valid
  by_cases h268 : j.val<268
  · let offset : Fin 12 := ⟨j.val-256,by omega⟩
    have atIndex : supportIndex_packet0 256 (by decide) offset=j := by
      apply Fin.ext
      change 256+(j.val-256)=j.val
      omega
    have valid := supportThrough268 offset
    rwa [atIndex] at valid
  omega

private def packedTree0_packet0 : ClippedChartTree 268 18 4 :=
  .split 0 true
  (.leaf (decodeClippedLeaf 16 3286740970804107320378127916611178240278377681563942217680493244552574767334228636502560992123835856079235293478027324704504272581899903620191842457134861854038020524881993945610221357243457223773172866622609436494185003471672119737992063157862531 (-5334838910398939591864347/1409260000000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3284988168603926696738207243489721939248209475078040510630468003886236638938377961684654323618968548736833708688754015551896410016698880578700458684264041262178660176478394210182245119886640429774984839546911810882568149417900991132036030176333955 (-133299846616549995986266311/35231500000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3269403560246129188916902637379485270198448140538247329489022688999737819097718054831571767539959660784702297538892250759245445368958952473185712369917895326532825267020909585691254794731046777373062743779908031124803500938815254036750112631963909 (-66333723330629753529117033/17615750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2631461778315343804406040583392617354879817216399921280227765069235584985946658658310294421306624291424014324182194293321781946791277603374377747483107948843334245826180723475193710702041440366766755947166036104135215150539241291741066895618564359 (-133218606895964780555450409/35231500000000000000000000:ℚ) true))))

private theorem packedTree0OK_packet0 : packedTree0_packet0.checkList model_packet0 (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false false)=true := by
  decide +kernel

private def packedTree1_packet0 : ClippedChartTree 268 18 4 :=
  .split 0 false
  (.leaf (decodeClippedLeaf 16 2834128184782519766150169796986112849785848060048047643389808345868748832623324087584815212321169960916855959843563696968488690447540169281460967470507058377083283728227481984545384591217145764359494268324489149485038223163048457626117694025642248 (-11813264889268303042001361/3100372000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1954149095869590414126050195025578759864935381960969362070588862362925040501864513802937980416774777106478984601845746197173831299169737130125596365314869134636841053226260625916599865010080164671682774522223607091193485680508277301263744417304707 (-1465452197435732561563150101/387546500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1315253397170932512937202599413680951273052726082054192360074501938900496197840999027315706413957243586156811617398491044662340736800529942014403158023496595388060172389372579578502252195906493680556166689051113719758901470795330121397605376237833 (-1464514062078826367572090041/387546500000000000000000000:ℚ) true)))

private theorem packedTree1OK_packet0 : packedTree1_packet0.checkList model_packet0 (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 0 true false).bisect 1 true false)=true := by
  decide +kernel

private def packedTree2_packet0 : ClippedChartTree 268 18 4 :=
  .split 0 false
  (.leaf (decodeClippedLeaf 16 2343161162071526372481781025167310722732778337696636042788035999075921628778530328907493509443850610403167526741339448569680599044207938070065927585947308543401326722660418232840326354140385705766055330887678018454395135975034856246809546622206216 (-184950408683955506089444941/48443312500000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1901648249809928101491057885365228394271070767803735533441403069262094843674922910271993051712936686285769257164656504038212909832552360658611480805522801570137982528910753429557204674500224433793764710364564829167376492831087890849118513274581257 (-1469429724220188258252635181/387546500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1005590468297884002825830329573545898309585645374490790702477942398843555163963181371234080045522785659292288830310619971310650102322250936353084684993342561957038228865232127597538226846639455917805099025911779263981288292914272279571067679723785 (-73356553563042157536409353/19377325000000000000000000:ℚ) true)))

private theorem packedTree2OK_packet0 : packedTree2_packet0.checkList model_packet0 (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 0 true false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree3_packet0 : ClippedChartTree 268 18 4 :=
  .split 1 true packedTree1_packet0 packedTree2_packet0

private theorem packedTree3OK_packet0 : packedTree3_packet0.checkList model_packet0 ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree1OK_packet0,packedTree2OK_packet0⟩

private def packedTree4_packet0 : ClippedChartTree 268 18 4 :=
  .split 2 false
  (.leaf (decodeClippedLeaf 16 2756056388968430277961028430544688768159434871453619374253355110787932373028466929154875401075644853778988122276291495635758579529239787903547111849484222906009688429795121479447028602943752420491644675134138112622103797985522540049029992529502469 (-23098775099011341330128157/6055414062500000000000000:ℚ) true))
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 1968690785094994846985487025173181164514810241126986753731199977202013716137746260878979987093645859762127684994534000842339706577309745718667452916396471670711160141870968582738130162337550786242636522351806324355984010666623766552829201483837701 (-738110185954489779710875767/193773250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1951278333327716069373875012940933223916270171501799896545398720530498008963427197878631915303724761306117774082791099470345451244003699849539782608499517399958620188525852950003786498262327991350076471128790835909736743515118093751451298296594693 (-4199148098951297878260231/1100984375000000000000000:ℚ) true)))

private theorem packedTree4OK_packet0 : packedTree4_packet0.checkList model_packet0 (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 0 true true).bisect 0 false false)=true := by
  decide +kernel

private def packedTree5_packet0 : ClippedChartTree 268 18 4 :=
  .split 1 false
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 2148867854259126154287034231915308518281261156810351928273638532821224631267350416079909454291447539484615362481529753265411681442392075727213828549058810892366933755873189181846963710314642298244195331674974256845050793329995809634257468361863431 (-134068373655520365641781081/35231500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1786058844742309064956393270201274300169860164528055826212310934977071169606360414940916556596905508309609358708051899806822250587494903518060525366721613402443804745901492829923096654102151097132329052134593296118986813162578487593551857256321287 (-92367128502111949192146963/24221656250000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 964890262640017501610689708353818419864746289371336438658959460701968680061991050806814849527515338340459247545413787952175256650269100085234228205811636203818671070328613732571494351182039131993936384944804977327952269816470706484320908661473543 (-737297003131582451901725169/193773250000000000000000000:ℚ) true))

private theorem packedTree5OK_packet0 : packedTree5_packet0.checkList model_packet0 (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 0 true true).bisect 0 false true)=true := by
  decide +kernel

private def packedTree6_packet0 : ClippedChartTree 268 18 4 :=
  .split 0 false packedTree4_packet0 packedTree5_packet0

private theorem packedTree6OK_packet0 : packedTree6_packet0.checkList model_packet0 ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 0 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree4OK_packet0,packedTree5OK_packet0⟩

private def packedTree7_packet0 : ClippedChartTree 268 18 4 :=
  .split 0 true packedTree3_packet0 packedTree6_packet0

private theorem packedTree7OK_packet0 : packedTree7_packet0.checkList model_packet0 (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree3OK_packet0,packedTree6OK_packet0⟩

private def packedTree8_packet0 : ClippedChartTree 268 18 4 :=
  .split 1 false packedTree0_packet0 packedTree7_packet0

private theorem packedTree8OK_packet0 : packedTree8_packet0.checkList model_packet0 ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree0OK_packet0,packedTree7OK_packet0⟩

private def packedTree9_packet0 : ClippedChartTree 268 18 4 :=
  .split 2 false
  (.leaf (decodeClippedLeaf 16 2997937284127646542854289274096891601436441823596335801117818409062765611669993596391505502347278802492297882998430842313845296372655716592480859253091237325056597730360785296089099689627255630085488756863168730165152065175618682491943582842237186 (-1467193862712193492373244459/387546500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2773213606855132358274274347389242215339560033130209194333476962643431030210600766170134219381283750028943708086547577457721136769785342248350707791972022660595648196403780207996463319507913302713892531507004697072436331111239755670650128473010434 (-1477753060972030749273873393/387546500000000000000000000:ℚ) true))

private theorem packedTree9OK_packet0 : packedTree9_packet0.checkList model_packet0 (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true false).bisect 2 true true).bisect 1 false false)=true := by
  decide +kernel

private def packedTree10_packet0 : ClippedChartTree 268 18 4 :=
  .split 0 true
  (.leaf (decodeClippedLeaf 16 2351528530401398303921332896819601915736508277610129683805396639463794848395262958745817241110071096085126601284595486375723503622039550393471828241318790880698340909782410497607925497495896295568018960777753681754261234291720202116434551345332355 (-369480373838155111441338801/96886625000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2400774968666912872904626376530976801509489383687337990441636464143701303298989403331074513192803005492295709913773679335758570854395639781931203403205026079662432040662507946363569477161144567257701203863936422637742843310122128431875351691067521 (-182632317893002109569046067/48443312500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1460020757097196468210162059220842946571396370253486515169377311533377245372952107218086992896310642195115096305494298867220089267782459845965641393087215128056664709030797440300720944872275689494729007436310881623689825125823086437956131168989447 (-1477397043269376439350586221/387546500000000000000000000:ℚ) true)))

private theorem packedTree10OK_packet0 : packedTree10_packet0.checkList model_packet0 (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true false).bisect 2 true true).bisect 1 false true)=true := by
  decide +kernel

private def packedTree11_packet0 : ClippedChartTree 268 18 4 :=
  .split 1 false packedTree9_packet0 packedTree10_packet0

private theorem packedTree11OK_packet0 : packedTree11_packet0.checkList model_packet0 ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true false).bisect 2 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree9OK_packet0,packedTree10OK_packet0⟩

private def packedTree12_packet0 : ClippedChartTree 268 18 4 :=
  .split 2 true packedTree8_packet0 packedTree11_packet0

private theorem packedTree12OK_packet0 : packedTree12_packet0.checkList model_packet0 (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree8OK_packet0,packedTree11OK_packet0⟩

private def packedTree13_packet0 : ClippedChartTree 268 18 4 :=
  .split 0 true
  (.leaf (decodeClippedLeaf 16 3275415634806106160468493899238209718030518594954982106226433788207506306813528222890257459993237343377192274699349299601183707347184695543730828222928868430498208785490804543921821799725467379737610888785900165249609072266164854837642720419860611 (-66455703706784103043839891/17615750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2717563426322503730686916628984311082093977134900599563709024149128811648338853560124390466128447074999273814588122011177007716777850718854046697334969821111258811739350710341195369959310809084083440428195975148733003621486460048788226902945997059 (-67256027031363925734564891/17615750000000000000000000:ℚ) true))

private theorem packedTree13OK_packet0 : packedTree13_packet0.checkList model_packet0 (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true true).bisect 2 true false).bisect 1 false false)=true := by
  decide +kernel

private def packedTree14_packet0 : ClippedChartTree 268 18 4 :=
  .split 2 false
  (.leaf (decodeClippedLeaf 16 3280657084854319807040173315311472261785403535954142311062457070564097867044046478547710269223423331088389246681752173912908918107013748952581149512422440079328581283831313986914311412845971404989640424718290930155220405931663966490475667272954116 (-66562048125272173683290709/17615750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3118045467132385316420970327418974923445470009457293117077844148309508822747855976028675212886339049135686483008157421738494085440165115795565334261971054354402339684460866514254288797017208330630081979405478502937092391310508324321501000547172612 (-3352913105028805171416459/880787500000000000000000:ℚ) true))

private theorem packedTree14OK_packet0 : packedTree14_packet0.checkList model_packet0 (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true true).bisect 2 true false).bisect 1 false true).bisect 0 false false).bisect 1 false false)=true := by
  decide +kernel

private def packedTree15 : ClippedChartTree 268 18 4 :=
  .split 2 false
  (.leaf (decodeClippedLeaf 16 2393513787465751818336151355851849183501139783613177221477439315874681787127001053257896288700279411316497806455137993999150294975754756324842540157512629023091074127488021416984704224335908316410307164948846445445212069067184471846486374579618052 (-2095121103576125073989451/550492187500000000000000:ℚ) true))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 1989903379962663036866002327754994405642004921375522362526715674963955195015221959848698006558618486912885026944515054503679750784292073798601031796257646257236077408304844583528208067955325588440239145936548076552896888148044702473775724779724930 (-1180322722482909673633017/310037200000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1803725566653704882753234398182759438005223468634502483870169868353463778189254833579402960117042211629174241742856646719987940250798298626738906627021215691663244231051063060096600333833621037565567164795688380114182255167346495223389079029727493 (-13405699141200806558513829/3523150000000000000000000:ℚ) true)))

private theorem packedTree15OK : packedTree15.checkList model_packet0 (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true true).bisect 2 true false).bisect 1 false true).bisect 0 false false).bisect 1 false true)=true := by
  decide +kernel

private def packedTree16 : ClippedChartTree 268 18 4 :=
  .split 1 false packedTree14_packet0 packedTree15

private theorem packedTree16OK : packedTree16.checkList model_packet0 ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true true).bisect 2 true false).bisect 1 false true).bisect 0 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree14OK_packet0,packedTree15OK⟩

private def packedTree17 : ClippedChartTree 268 18 4 :=
  .split 1 true
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 1775607878183750908311997795559757689748397305697960830556846776863358399599005844093464252142111811578619535646985538176811248232994911739864276078996369521484729948835857166973513162405631638034821943835860880985074989635530981043885257740529926 (-33572854796394990662677659/8807875000000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2206107679013780745983572812504603117613282738734684497367736045385523035839240476698962862884918327782242908922798950330912319880705042504510856740115313672315701508179001826704434690963167441277552935303474037856298069370124136051587809514209542 (-3690093388810321197331689/968866250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1625108265881308787803470932941829532694437216020635080398057255961671533313745516277511737019251813437622120865204086673752732081353146534829898062485933145410807340828705024166167466626025621380428190774799539155176238093959347941832234753913094 (-1476194334511212177639383097/387546500000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 2048560288018961469737825298499619130442036018307337992594172074822965594455025685191220760061282293165284015781845921879296410068037558405505087206341872697780865796807817938680352454222631234300380376734716739972869770533845835385344785638035718 (-13390803598027186794751431/3523150000000000000000000:ℚ) true))

private theorem packedTree17OK : packedTree17.checkList model_packet0 ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true true).bisect 2 true false).bisect 1 false true).bisect 0 false true)=true := by
  decide +kernel

private def packedTree18 : ClippedChartTree 268 18 4 :=
  .split 0 false packedTree16 packedTree17

private theorem packedTree18OK : packedTree18.checkList model_packet0 (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true true).bisect 2 true false).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree16OK,packedTree17OK⟩

private def packedTree19 : ClippedChartTree 268 18 4 :=
  .split 1 false packedTree13_packet0 packedTree18

private theorem packedTree19OK : packedTree19.checkList model_packet0 ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true true).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree13OK_packet0,packedTree18OK⟩

private def packedTree20 : ClippedChartTree 268 18 4 :=
  .leaf (decodeClippedLeaf 16 2577372017347734743665379104316310982970060977523279208942374130185930151580383542111955765547364914544211736843690923636414782464393375995456268171302762675094227406430933428114175558421913834394935654607694694566979421485645485514457575307726979 (-739142784557954767431986199/193773250000000000000000000:ℚ) true)

private theorem packedTree20OK : packedTree20.checkList model_packet0 (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true true).bisect 2 true true).bisect 1 false false)=true := by
  decide +kernel

private def packedTree21 : ClippedChartTree 268 18 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 3018210522462082114631722081952141074800801201690262921072076113081065168170171794299628906141144602334702540875944022045343433949916995737532523878325445061510036151816456478921239058305164512412379507682599456342026727581703343597839569925271812 (-2938398741179934580433079/775093000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2387081054964013378079687017095650685847507513601501814120557544369080053092396189682154147252217174255921362804321614377844694812510779201937746435095129143879456476126263937608881648258384029110971672778502486761528857098160541032010069777817860 (-67103372322048629952177513/17615750000000000000000000:ℚ) true))

private theorem packedTree21OK : packedTree21.checkList model_packet0 (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true true).bisect 2 true true).bisect 1 false true).bisect 2 true false).bisect 0 false false)=true := by
  decide +kernel

private def packedTree22 : ClippedChartTree 268 18 4 :=
  .split 1 false
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2966691932231632793215868858196435085709056937532709047508735279802079545864592399523652905936948862383032926397428909845412149625561750999282717961154375051992689864237112315875029712343398237199377338343567571448694521167263578225716992096219265 (-366913109257233466892195367/96886625000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2298101846165890028283008786928870934331674041949455439475649545533897624926009921892178509922774893188521999456846996930742788805219956060226122541784650940113851086760891214696783443749016049272672413828875688646648562870122507322498159716507910 (-367854699526458149721077289/96886625000000000000000000:ℚ) true)))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 1852375165533613649249461626405426581259374269304026250981478330193218694646079890202063168749964237243703859244551994418355875126781323836650099833007968553861188038398111872378316412891557014666076841659195666241971428247800136610919985516257542 (-184128073967080155040369023/48443312500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1567024728925443788116348558522050831279804045643570395475687869601322669979192569531804843871179897713876331799109102103078129083769113947254468229800545131661351701013634797119682172349014238019213221735230623532564479952089413295528220844454150 (-734543683261184732410942953/193773250000000000000000000:ℚ) true)))

private theorem packedTree22OK : packedTree22.checkList model_packet0 (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true true).bisect 2 true true).bisect 1 false true).bisect 2 true false).bisect 0 false true)=true := by
  decide +kernel

private def packedTree23 : ClippedChartTree 268 18 4 :=
  .split 0 false packedTree21 packedTree22

private theorem packedTree23OK : packedTree23.checkList model_packet0 ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true true).bisect 2 true true).bisect 1 false true).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree21OK,packedTree22OK⟩

private def packedTree24 : ClippedChartTree 268 18 4 :=
  .leaf (decodeClippedLeaf 16 1536916846522726591034165980773047819782380649855013089635108719697679632282421235589097655983959271303089102712432590736576888637668181452123400497272751908241972653263608952473042801588804007195475139208015535036027865431789557155679607902449922 (-1476866263733617305354097713/387546500000000000000000000:ℚ) true)

private theorem packedTree24OK : packedTree24.checkList model_packet0 ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true true).bisect 2 true true).bisect 1 false true).bisect 2 true true)=true := by
  decide +kernel

private def packedTree25 : ClippedChartTree 268 18 4 :=
  .split 2 true packedTree23 packedTree24

private theorem packedTree25OK : packedTree25.checkList model_packet0 (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true true).bisect 2 true true).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree23OK,packedTree24OK⟩

private def packedTree26 : ClippedChartTree 268 18 4 :=
  .split 1 false packedTree20 packedTree25

private theorem packedTree26OK : packedTree26.checkList model_packet0 ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true true).bisect 2 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree20OK,packedTree25OK⟩

private def packedTree27 : ClippedChartTree 268 18 4 :=
  .split 2 true packedTree19 packedTree26

private theorem packedTree27OK : packedTree27.checkList model_packet0 (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree19OK,packedTree26OK⟩

private def packedTree28 : ClippedChartTree 268 18 4 :=
  .split 1 true packedTree12_packet0 packedTree27

private theorem packedTree28OK : packedTree28.checkList model_packet0 ((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree12OK_packet0,packedTree27OK⟩

private theorem tree_checked_packet0 : tree_packet0.check model_packet0 ((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false)=true := by
  rw [show tree_packet0=packedTree28 from rfl]
  apply ClippedChartTree.check_of_checkList
  exact packedTree28OK

private theorem numeric310Signed330TailsG0S5CompactSplitPartTbjcGrouped4Support16 (p : ℝ) (hL : (25003/8000 : ℝ)≤p) (hU : p≤(100211/32000 : ℝ)) (X : Matrix3)
    (chart : ChartFacts model_packet0.core.parameters p X model_packet0.core.orders model_packet0.core.signs)
    (mainPos : ∀ i,0<signedPair X model_packet0.core.signs i (model_packet0.core.orders i 0))
    (bank : ∀ j,(model_packet0.bank j).eval (chartPoint p X)≤(model_packet0.bank j).bound)
    (ranges : ((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).Contains X model_packet0.core.orders model_packet0.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(25003/8000 : ℝ) by norm_num).trans_le hL
  have hCore : ChartReplayFacts model_packet0.core p (25003/8000:ℚ) (100211/32000:ℚ) (100211/68211:ℚ) supportGrid310SharedP100211D32000N64 X := by
    refine ⟨chart,pPositive,by norm_num,by norm_num,(by simpa using hL),(by simpa using hU),by norm_num,by norm_num,
      by norm_num,by decide,supportGridValid310SharedP100211D32000N64,support_checked_packet0,(fun j => Fin.elim0 j),mainPos,?_⟩
    simp only [model_packet0,asRow,Row.eval]
    simp
  exact tree_packet0.sound ⟨hCore,cap_checked_packet0,bank⟩ ranges tree_checked_packet0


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

private def supportWords_packet1 : Array ℕ := #[1014452510940253662327652817136443675892448625030115121773562246639728375524493242705821622767375645195977298653892411854269913831663141027690700045798722992087801579709704872918016717820610069086279010246678453965044605692331381560122487504877036264355895043390974060053816569871321604519382891392977137612336402304181662664577879434625939116091572465215801698280204733741309972979265124149279424688958275337500241,
  517133075676665994491393713777257767612879572402926586112114848042591243018043615658525529397802812199435722363970071712066504166884417084711915859369364616914498549265460331048762251741406915605271072297406264469788832293908600714843984418577338882066955524066188244694431437109049466742952361246483185856552280789780067887012845690544484916829214966059589798628223216132098022425782169625278925217546268856332478,
  885127483327757569918217185534798788252320179860362680405192115484666219203796207571290420343972627069614937245316318584691901154310683526819300163883245402303720234006557446141361602332517713308362587094215842843217184230953143783653577206839381512255441171111691010245687206744242345062309786804521692722601014764465736066438705478881581580314615295896856328106219299651814277881770000112741040044922603357528615,
  414972092521894269732029030358223035433053068894293391907212076758213165910424124756039670241639786169276567443934849790892929922722506793130257234093654707743761608390051454932937407679618001476020266033404881491338696455538416971689289318555649211946933841249353088927343786041522733072083662803260578051110456719852292088658413674862511514772526324656329021421842934088251540294138132553403613398437302720683464,
  845322531764213712065952398833549955729198175057582228735976498131971068686870785401678016557698743848463701991908875400038808709902196933881072842762158099621842930238951210527256636629627864626561144278577380709368407992201609142779060471016089660066907151440873089970749032046055545143515158160195760686848050768871291010123282185597963281867095449587333780511106094452755646522581423428667057373328386649763361,
  1046349327673576291047625134504592382218207785081297341336190567150871060681054699613990053308382543373568387694033192626186573100748578279759848546742229045675392390022554505887381491125782880347046779770421522941421688012089128199755679391106198845469430531361958360980123546214403876053969782297103950464865830451796050364730712691850691151773686946200234289153919972157931685423960644116787250206888808241827696,
  665163318593641745590675628407700495995726274745413582936377419628265444882953488013819146328705335387508086726084858069063158926871554418321828690570560404719132956546342663647000515268850024654149643664407454442785602136165034982142715968346697873822273594912130794570465042599585313804374357226268546964685390523801629373166297587640419465165425221365344525375515063912151428749298599214016901245762643251419078,
  343244568624622318692737603176855973613958563252885983720481384070100317924806570635288266839298220735924718025508083954208275044367059089295871294498966213750586548722138889923371091376150702642118265462767116650251070953803967471660321007439389753411203480722660649413208201364486938432662735455516625027133351376691302936934549010990771720599482037127036708654939081005414572492635691225884307171732244034816282,
  357753521919726428437245210213205636284558502510846397348007376887176928626555542340708457338614155357265075672698934237064712764573935123569095287678655121903018210202156953782705006198755528617859776479998226515826735211767593416523225648239981881068818581422709164586377365942116631019514476870235757638416426808358492117405171551784742881591130390794943774913035972175542761157659107901824778344209575192164276,
  64917989439471730162125820739280427514052953431583019830688345274343762964288207328604308027405269825691007504781001981360270839040285580848455619456745084010158560232093652682596502877742602083851643765543291473394424384678357089866]

private def model_packet1 : ClippedChartReplay 64 153 14 4 where
  core := ⟨⟨(8006942047/7046300000:ℚ),(924517999917/387546500000:ℚ),(877/1250:ℚ),(1241486633507/5000000000000:ℚ),(1729199630963/10000000000000:ℚ)⟩,![![0,1,2],![1,0,2],![2,0,1]],![![true,true,true],![true,true,false],![true,true,true]],
    (fun j => decodeChartSupport supportGrid310SharedP100211D32000N64 (by decide) (100211/68211:ℚ) supportWords_packet1[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(3831827532469/5000000000000:ℚ),(15094459/50000000:ℚ),(15094459/50000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(80000000027/80000000000:ℚ),(3532273/50000000:ℚ),(3532273/50000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(3574071782469/5000000000000:ℚ),(10124787/25000000:ℚ),(15094459/50000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(3/4:ℚ),(1:ℚ)⟩,⟨(3151726257469/5000000000000:ℚ),(26462279/100000000:ℚ),(25404689/50000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3574071782469/5000000000000:ℚ),(15094459/50000000:ℚ),(10124787/25000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(3/4:ℚ),(1:ℚ)⟩,⟨(2909392332469/5000000000000:ℚ),(9038909/25000000:ℚ),(25404689/50000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(3151726257469/5000000000000:ℚ),(25404689/50000000:ℚ),(26462279/100000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(3/4:ℚ),(1:ℚ)⟩,⟨(2610738916569/5000000000000:ℚ),(45848993/100000000:ℚ),(45848993/100000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(2909392332469/5000000000000:ℚ),(25404689/50000000:ℚ),(9038909/25000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(4111740683507/5000000000000:ℚ),(6586391/100000000:ℚ),(42594919/100000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3316316031201/5000000000000:ℚ),(10124787/25000000:ℚ),(10124787/25000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(4111740683507/5000000000000:ℚ),(42594919/100000000:ℚ),(6586391/100000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(4111740683507/5000000000000:ℚ),(42594919/100000000:ℚ),(1554967/100000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(249519287773/312500000000:ℚ),(21170389/50000000:ℚ),(2323563/20000000:ℚ)⟩⟩]
  capPower := ![![⟨(1145957146429/10000000000000:ℚ),(1145957146429/10000000000000:ℚ)⟩,⟨(1017324736833/2500000000000:ℚ),(1145957146429/10000000000000:ℚ)⟩,⟨(1145957146429/10000000000000:ℚ),(1145957146429/10000000000000:ℚ)⟩,⟨(1017324736833/2500000000000:ℚ),(1017324736833/2500000000000:ℚ)⟩,⟨(1017324736833/2500000000000:ℚ),(1017324736833/2500000000000:ℚ)⟩,⟨(1017324736833/2500000000000:ℚ),(1017324736833/2500000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1145957146429/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1145957146429/10000000000000:ℚ),(1145957146429/10000000000000:ℚ)⟩,⟨(1145957146429/10000000000000:ℚ),(1145957146429/10000000000000:ℚ)⟩,⟨(1145957146429/10000000000000:ℚ),(1145957146429/10000000000000:ℚ)⟩],![⟨(1145957146429/10000000000000:ℚ),(1145957146429/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1145957146429/10000000000000:ℚ)⟩,⟨(1145957146429/10000000000000:ℚ),(1145957146429/10000000000000:ℚ)⟩,⟨(1017324736833/2500000000000:ℚ),(1017324736833/2500000000000:ℚ)⟩,⟨(1017324736833/2500000000000:ℚ),(1017324736833/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1017324736833/2500000000000:ℚ)⟩],![⟨(1017324736833/2500000000000:ℚ),(1017324736833/2500000000000:ℚ)⟩,⟨(1017324736833/2500000000000:ℚ),(1017324736833/2500000000000:ℚ)⟩,⟨(1017324736833/2500000000000:ℚ),(1017324736833/2500000000000:ℚ)⟩,⟨(1017324736833/2500000000000:ℚ),(1017324736833/2500000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1145957146429/10000000000000:ℚ),(1145957146429/10000000000000:ℚ)⟩,⟨(1017324736833/2500000000000:ℚ),(1145957146429/10000000000000:ℚ)⟩,⟨(1145957146429/10000000000000:ℚ),(1145957146429/10000000000000:ℚ)⟩,⟨(1017324736833/2500000000000:ℚ),(1017324736833/2500000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1017324736833/2500000000000:ℚ),(1017324736833/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1017324736833/2500000000000:ℚ)⟩,⟨(1017324736833/2500000000000:ℚ),(1017324736833/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1017324736833/2500000000000:ℚ),(1145957146429/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1145957146429/10000000000000:ℚ)⟩,⟨(1017324736833/2500000000000:ℚ),(1017324736833/2500000000000:ℚ)⟩,⟨(1017324736833/2500000000000:ℚ),(1017324736833/2500000000000:ℚ)⟩,⟨(1017324736833/2500000000000:ℚ),(1017324736833/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1017324736833/2500000000000:ℚ)⟩],![⟨(1017324736833/2500000000000:ℚ),(1017324736833/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1017324736833/2500000000000:ℚ)⟩,⟨(1017324736833/2500000000000:ℚ),(1017324736833/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1017324736833/2500000000000:ℚ),(1145957146429/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1145957146429/10000000000000:ℚ)⟩,⟨(1017324736833/2500000000000:ℚ),(1017324736833/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1145957146429/10000000000000:ℚ),(1145957146429/10000000000000:ℚ)⟩,⟨(1145957146429/10000000000000:ℚ),(1145957146429/10000000000000:ℚ)⟩,⟨(1145957146429/10000000000000:ℚ),(1145957146429/10000000000000:ℚ)⟩,⟨(1145957146429/10000000000000:ℚ),(1145957146429/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1145957146429/10000000000000:ℚ),(1145957146429/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1145957146429/10000000000000:ℚ)⟩,⟨(1145957146429/10000000000000:ℚ),(1145957146429/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1145957146429/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1145957146429/10000000000000:ℚ),(1145957146429/10000000000000:ℚ)⟩,⟨(1145957146429/10000000000000:ℚ),(1145957146429/10000000000000:ℚ)⟩,⟨(1145957146429/10000000000000:ℚ),(1145957146429/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1145957146429/10000000000000:ℚ)⟩],![⟨(1145957146429/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(1145957146429/10000000000000:ℚ),(26264355629/2000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(26264355629/2000000000000:ℚ)⟩],![⟨(1145957146429/10000000000000:ℚ),(26264355629/2000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(26264355629/2000000000000:ℚ)⟩,⟨(1145957146429/10000000000000:ℚ),(1145957146429/10000000000000:ℚ)⟩,⟨(1145957146429/10000000000000:ℚ),(1145957146429/10000000000000:ℚ)⟩,⟨(1145957146429/10000000000000:ℚ),(1145957146429/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1145957146429/10000000000000:ℚ)⟩]]
  bank := ![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(3/100:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(3/100:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(3/100:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(1/4:ℚ),(-1:ℚ),(0:ℚ),(1/4:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)]

private def tree_packet1 : ClippedChartTree 153 14 4 :=
  .split 1 false
  (.split 1 true
  (.split 0 false
  (.split 2 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2832183182275697310058177799921400274666658427406357124938691160886020904322095652967372171802262578111920248903246123898155994802963378450982090932428214012687622441631888223123841123110380509684220813284064172446957602522687676193440812213743872 (-733761799342299816600337833/193773250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2762786942083549773513542250194939273159817277947403184900560156826557568311165738845796101241658838851529139401557037974370947181625285238587261062250026126350954037541432410238516866709927272901971270875147084307656236449641384602764585657168001 (-1458904155909613912183718793/387546500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2387069099422510518027440058250387459318949961105690877196959758602034326091904066061648728000188037482493270804988647612304181908521313828465336979009033788533667675014144252224245749932718321050200265751729750156335233110632747912960965538230532 (-736333236872148464873287167/193773250000000000000000000:ℚ) true)))
  (.split 2 true
  (.split 0 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2765735324480931512825805609880218074077789851636659161595989874417637913755998913719558111709491323056775865555865540521516771127801154902243508958216296358653093529367548951456331301697124046938623688052892393957485380009542559817297008785735809 (-730434163140922834214064153/193773250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1633799267333557340407819624917718468707350943249099963995371766462128021273741150174607878121348287870999745734771963862652011469918043392647898890019551158021390176698811601241746434203771273896562281985759110402682822068980475233935161079759110 (-11756274029793096842287833/3100372000000000000000000:ℚ) true)))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2149774391658821630984092320763959446113182823583267264484670180571011905188044848353356933188443483632923914976369585200567947991608485481269688374196782757312236766315021490779008283927155804011510304559092383863119098217061919972076738487619713 (-16666226651022720232303623/4403937500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 773952841466414368059128677659593401113080167049462583192770641846097792630271848704387458995753321598348214075253120081712108320809024667285497891869018073360233148262836704156767459840689775808186562199715903819783536050325175710130657776005383 (-732932675428654177729749411/193773250000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 2124508164954589966553537597822951948708190838691853075396520621927723700770913400640947646081025015711793461773061780157205091608025791827340084007849585479966164263402168794049748264907805340167289798057009861267022250381343648526234114749276289 (-1471757103224516293089144459/387546500000000000000000000:ℚ) true))))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2284498549737255788486658141543630577856744920973338962698176253991239484686611591560917487837297226077173724465739206997971741884643139015884360886379127936061313379168107948761691523007272365860774938096543758080974694728669912825497726129569921 (-739805538904112429148112167/193773250000000000000000000:ℚ) true))
  (.split 2 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 1983363542479096487086028591870963929594734435475586333959567951542188335316201035368041689872877186545005657864515300273135175984496190583065569169966324456021453985918912604957302056312285379758649874553333378284213829547266626329166747559846150 (-66892560848615517199441383/17615750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1806923530747555211536828558604661658360193657514550978591663109140827608741630267184198035470249350697909598011978064269508519697476203359381382531543854552162024950287077484848557057377523555928415194346264778620963526888412866613472286392697095 (-736825534999551047996003499/193773250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1354712518642479492508951921743564493323400563076450444548568051805521379314551089798031973678902298370516421300334418810217054871813474136793393391045280088830841188938626661858977121433295716428254628132226353504623453092342390551682595514495240 (-22539290874499597469105499/6055414062500000000000000:ℚ) true)))))
  (.split 1 true
  (.split 0 false
  (.split 2 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2238827339319677170131299402267927816900608559004520643621302616260927097920836059206371258328312442143242893185739311651331058416715005505138511631868089177260727065159608574866535048715311222939183360036608984019176245434556799442476601967624321 (-146641978480658944685637627/38754650000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2091688328150612261685303315514284170835842997390582231261093315830556941386322976194110809160425871105110424489206786174794529758351668200689897823427762834084917362909896675402219865213233111033863991382939360141771750800748282405513060841300097 (-14529493538909899484397/3875465000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1902856723238162576494890374275775817550070870963824237865731413986872070803864991238303715293590857824433453648592789369627453293689359620467216902009781547004412982813169863851789139774536337751819288375872564413946948110034646123524329144795265 (-358061804139914071377913317/96886625000000000000000000:ℚ) true)))
  (.split 2 true
  (.split 0 true
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 1579733651871336014986624457088852968571906064403911960616699497209818362418142820644955546672093154257958481754081121788357039922826725076359504033117169676882162939953125943703294461143098382905912423578168720725229796718732287054567125534388486 (-5750894411510096171385927/1513853515625000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1315432547964953302333483623697601418426419618847332370219564507068781426300764653901330918887964976699802611619322911636586841634064806039025398501479690134192040921808265413799056145763939659336428222019392800805210345460893536841783213782520070 (-29582067919506482314945911/7750930000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 978564536956657471202308166640739845538763084265566165892393216704937414890692814106324577696080691287918678638789625473452347334565336019513666510971199314965840414404880531699476743034071509204567228498012680602266833349527980887302361738817799 (-184601396913347130278644539/48443312500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1341810952592112124654504656433134047909618735784524385834566420353897863720690767887221184502525775813996915188471623794850951553445773425086804599767332848498110031630216468022979976999800881618388457801321919015945266265482736940157058160800008 (-23270289480760567447921329/6250750000000000000000000:ℚ) true))))
  (.split 0 false
  (.split 2 true
  (.split 0 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2723297267561495604506688961418714429463909574201493640481868408763781098588607560692337293102386466247240439366924886546843303926915507262748310938422211285645165218937202451528781003829508872328240525242370598828931946186652634374434068063760513 (-66298073541374036129759283/17615750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1684634620507019202149099772445261143909581967483241031513596631148270267280422770830287664702954627618091388618669486113423094801422938472950409980898700177214616582789938132757418179678357583164646538987385122497984095275662378811695401203548416 (-66551733846805819275609393/17615750000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1895644562361855664249081177930183649248867890150545262963774611130179935971000745115727606265608158999952931836550618614948446058630930783411212486002457342823216865194448648733010277888864376510765989225113667379542919113566280609826080561741953 (-734493458234668797769878393/193773250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2059197490136875771481386389834183984931361958011002309514022723730267306989305658179512217130715471015252028784216676359883178083481742860979902075467425268211359996343538696330426508400142382461422558310255449777135081985769439760506420313178241 (-726139971968579332829868813/193773250000000000000000000:ℚ) true)))
  (.split 2 true
  (.split 2 false
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2027743346038932033212944446967522066047625805218527458552063733169370094883296748456620898281738485109945036109346806597084539196933110933900403894262273556522241611126332112875146554228945146485387953257071169143554796657067979968254990166126854 (-736683185526203953832908611/193773250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1485038548169939762928296331531864609166204190950076072885705084104315866883408445049652272393628027547632418690637220437836891420722119431544546939697386159229363165390400315789893499289088588956237378853912217259853125775517264481564328156885255 (-183946618426920428248935171/48443312500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 980988829047773836699884218800500300129546710457228612314801585724713745360303789223074749472894943715852168336737771991860389637211623909054716340062568880520776803755121611607913191213557616723250128849689996399074472115967734537279440538792200 (-739817142411728878953436917/193773250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 357987801378042603694875305677524002212923474785285459707852867893552251259583988694604379111289551493991741527012833787808649549315311207992349900052802777846900778168024782192493907554689169971014979261825508484567836616990058262592440315662465 (-733668788742189006748360713/193773250000000000000000000:ℚ) true)))))

private theorem cap_checked_packet1 : ∀ j,ClippedCapPowers.Valid (model_packet1.capPower j) (model_packet1.caps j) (25003/8000:ℚ) := by
  decide +kernel

private def supportIndex_packet1 {n : ℕ} (start : ℕ) (bound : start+n≤153) (j : Fin n) :
    Fin 153 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le bound⟩

private theorem supportThrough32_packet1 : ∀ j : Fin 32,((model_packet1.core.support (supportIndex_packet1 0 (by decide) j)).witness).Valid supportGrid310SharedP100211D32000N64 (100211/68211:ℚ) := by
  have packed : ∀ j : Fin 32,((model_packet1.core.support (supportIndex_packet1 0 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem supportThrough64_packet1 : ∀ j : Fin 32,((model_packet1.core.support (supportIndex_packet1 32 (by decide) j)).witness).Valid supportGrid310SharedP100211D32000N64 (100211/68211:ℚ) := by
  have packed : ∀ j : Fin 32,((model_packet1.core.support (supportIndex_packet1 32 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem supportThrough96_packet1 : ∀ j : Fin 32,((model_packet1.core.support (supportIndex_packet1 64 (by decide) j)).witness).Valid supportGrid310SharedP100211D32000N64 (100211/68211:ℚ) := by
  have packed : ∀ j : Fin 32,((model_packet1.core.support (supportIndex_packet1 64 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem supportThrough128_packet1 : ∀ j : Fin 32,((model_packet1.core.support (supportIndex_packet1 96 (by decide) j)).witness).Valid supportGrid310SharedP100211D32000N64 (100211/68211:ℚ) := by
  have packed : ∀ j : Fin 32,((model_packet1.core.support (supportIndex_packet1 96 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem supportThrough153 : ∀ j : Fin 25,((model_packet1.core.support (supportIndex_packet1 128 (by decide) j)).witness).Valid supportGrid310SharedP100211D32000N64 (100211/68211:ℚ) := by
  have packed : ∀ j : Fin 25,((model_packet1.core.support (supportIndex_packet1 128 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem support_checked_packet1 : ∀ j,((model_packet1.core.support j).witness).Valid supportGrid310SharedP100211D32000N64 (100211/68211:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases h32 : j.val<32
  · let offset : Fin 32 := ⟨j.val-0,by omega⟩
    have atIndex : supportIndex_packet1 0 (by decide) offset=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have valid := supportThrough32_packet1 offset
    rwa [atIndex] at valid
  by_cases h64 : j.val<64
  · let offset : Fin 32 := ⟨j.val-32,by omega⟩
    have atIndex : supportIndex_packet1 32 (by decide) offset=j := by
      apply Fin.ext
      change 32+(j.val-32)=j.val
      omega
    have valid := supportThrough64_packet1 offset
    rwa [atIndex] at valid
  by_cases h96 : j.val<96
  · let offset : Fin 32 := ⟨j.val-64,by omega⟩
    have atIndex : supportIndex_packet1 64 (by decide) offset=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have valid := supportThrough96_packet1 offset
    rwa [atIndex] at valid
  by_cases h128 : j.val<128
  · let offset : Fin 32 := ⟨j.val-96,by omega⟩
    have atIndex : supportIndex_packet1 96 (by decide) offset=j := by
      apply Fin.ext
      change 96+(j.val-96)=j.val
      omega
    have valid := supportThrough128_packet1 offset
    rwa [atIndex] at valid
  by_cases h153 : j.val<153
  · let offset : Fin 25 := ⟨j.val-128,by omega⟩
    have atIndex : supportIndex_packet1 128 (by decide) offset=j := by
      apply Fin.ext
      change 128+(j.val-128)=j.val
      omega
    have valid := supportThrough153 offset
    rwa [atIndex] at valid
  omega

private def packedTree0_packet1 : ClippedChartTree 153 14 4 :=
  .split 2 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2832183182275697310058177799921400274666658427406357124938691160886020904322095652967372171802262578111920248903246123898155994802963378450982090932428214012687622441631888223123841123110380509684220813284064172446957602522687676193440812213743872 (-733761799342299816600337833/193773250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2762786942083549773513542250194939273159817277947403184900560156826557568311165738845796101241658838851529139401557037974370947181625285238587261062250026126350954037541432410238516866709927272901971270875147084307656236449641384602764585657168001 (-1458904155909613912183718793/387546500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2387069099422510518027440058250387459318949961105690877196959758602034326091904066061648728000188037482493270804988647612304181908521313828465336979009033788533667675014144252224245749932718321050200265751729750156335233110632747912960965538230532 (-736333236872148464873287167/193773250000000000000000000:ℚ) true))

private theorem packedTree0OK_packet1 : packedTree0_packet1.checkList model_packet1 ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true true).bisect 1 false false).bisect 1 true false).bisect 0 false false)=true := by
  decide +kernel

private def packedTree1_packet1 : ClippedChartTree 153 14 4 :=
  .split 0 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2765735324480931512825805609880218074077789851636659161595989874417637913755998913719558111709491323056775865555865540521516771127801154902243508958216296358653093529367548951456331301697124046938623688052892393957485380009542559817297008785735809 (-730434163140922834214064153/193773250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1633799267333557340407819624917718468707350943249099963995371766462128021273741150174607878121348287870999745734771963862652011469918043392647898890019551158021390176698811601241746434203771273896562281985759110402682822068980475233935161079759110 (-11756274029793096842287833/3100372000000000000000000:ℚ) true)))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2149774391658821630984092320763959446113182823583267264484670180571011905188044848353356933188443483632923914976369585200567947991608485481269688374196782757312236766315021490779008283927155804011510304559092383863119098217061919972076738487619713 (-16666226651022720232303623/4403937500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 773952841466414368059128677659593401113080167049462583192770641846097792630271848704387458995753321598348214075253120081712108320809024667285497891869018073360233148262836704156767459840689775808186562199715903819783536050325175710130657776005383 (-732932675428654177729749411/193773250000000000000000000:ℚ) true)))

private theorem packedTree1OK_packet1 : packedTree1_packet1.checkList model_packet1 (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true true).bisect 1 false false).bisect 1 true false).bisect 0 false true).bisect 2 true false)=true := by
  decide +kernel

private def packedTree2_packet1 : ClippedChartTree 153 14 4 :=
  .leaf (decodeClippedLeaf 16 2124508164954589966553537597822951948708190838691853075396520621927723700770913400640947646081025015711793461773061780157205091608025791827340084007849585479966164263402168794049748264907805340167289798057009861267022250381343648526234114749276289 (-1471757103224516293089144459/387546500000000000000000000:ℚ) true)

private theorem packedTree2OK_packet1 : packedTree2_packet1.checkList model_packet1 (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true true).bisect 1 false false).bisect 1 true false).bisect 0 false true).bisect 2 true true)=true := by
  decide +kernel

private def packedTree3_packet1 : ClippedChartTree 153 14 4 :=
  .split 2 true packedTree1_packet1 packedTree2_packet1

private theorem packedTree3OK_packet1 : packedTree3_packet1.checkList model_packet1 ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true true).bisect 1 false false).bisect 1 true false).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree1OK_packet1,packedTree2OK_packet1⟩

private def packedTree4_packet1 : ClippedChartTree 153 14 4 :=
  .split 0 false packedTree0_packet1 packedTree3_packet1

private theorem packedTree4OK_packet1 : packedTree4_packet1.checkList model_packet1 (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true true).bisect 1 false false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree0OK_packet1,packedTree3OK_packet1⟩

private def packedTree5_packet1 : ClippedChartTree 153 14 4 :=
  .split 0 false
  (.leaf (decodeClippedLeaf 16 2284498549737255788486658141543630577856744920973338962698176253991239484686611591560917487837297226077173724465739206997971741884643139015884360886379127936061313379168107948761691523007272365860774938096543758080974694728669912825497726129569921 (-739805538904112429148112167/193773250000000000000000000:ℚ) true))
  (.split 2 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 1983363542479096487086028591870963929594734435475586333959567951542188335316201035368041689872877186545005657864515300273135175984496190583065569169966324456021453985918912604957302056312285379758649874553333378284213829547266626329166747559846150 (-66892560848615517199441383/17615750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1806923530747555211536828558604661658360193657514550978591663109140827608741630267184198035470249350697909598011978064269508519697476203359381382531543854552162024950287077484848557057377523555928415194346264778620963526888412866613472286392697095 (-736825534999551047996003499/193773250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1354712518642479492508951921743564493323400563076450444548568051805521379314551089798031973678902298370516421300334418810217054871813474136793393391045280088830841188938626661858977121433295716428254628132226353504623453092342390551682595514495240 (-22539290874499597469105499/6055414062500000000000000:ℚ) true)))

private theorem packedTree5OK_packet1 : packedTree5_packet1.checkList model_packet1 (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true true).bisect 1 false false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree6_packet1 : ClippedChartTree 153 14 4 :=
  .split 1 true packedTree4_packet1 packedTree5_packet1

private theorem packedTree6OK_packet1 : packedTree6_packet1.checkList model_packet1 ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true true).bisect 1 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree4OK_packet1,packedTree5OK_packet1⟩

private def packedTree7_packet1 : ClippedChartTree 153 14 4 :=
  .split 2 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2238827339319677170131299402267927816900608559004520643621302616260927097920836059206371258328312442143242893185739311651331058416715005505138511631868089177260727065159608574866535048715311222939183360036608984019176245434556799442476601967624321 (-146641978480658944685637627/38754650000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2091688328150612261685303315514284170835842997390582231261093315830556941386322976194110809160425871105110424489206786174794529758351668200689897823427762834084917362909896675402219865213233111033863991382939360141771750800748282405513060841300097 (-14529493538909899484397/3875465000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1902856723238162576494890374275775817550070870963824237865731413986872070803864991238303715293590857824433453648592789369627453293689359620467216902009781547004412982813169863851789139774536337751819288375872564413946948110034646123524329144795265 (-358061804139914071377913317/96886625000000000000000000:ℚ) true))

private theorem packedTree7OK_packet1 : packedTree7_packet1.checkList model_packet1 ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true true).bisect 1 false true).bisect 1 true false).bisect 0 false false)=true := by
  decide +kernel

private def packedTree8_packet1 : ClippedChartTree 153 14 4 :=
  .split 2 true
  (.split 0 true
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 1579733651871336014986624457088852968571906064403911960616699497209818362418142820644955546672093154257958481754081121788357039922826725076359504033117169676882162939953125943703294461143098382905912423578168720725229796718732287054567125534388486 (-5750894411510096171385927/1513853515625000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1315432547964953302333483623697601418426419618847332370219564507068781426300764653901330918887964976699802611619322911636586841634064806039025398501479690134192040921808265413799056145763939659336428222019392800805210345460893536841783213782520070 (-29582067919506482314945911/7750930000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 978564536956657471202308166640739845538763084265566165892393216704937414890692814106324577696080691287918678638789625473452347334565336019513666510971199314965840414404880531699476743034071509204567228498012680602266833349527980887302361738817799 (-184601396913347130278644539/48443312500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1341810952592112124654504656433134047909618735784524385834566420353897863720690767887221184502525775813996915188471623794850951553445773425086804599767332848498110031630216468022979976999800881618388457801321919015945266265482736940157058160800008 (-23270289480760567447921329/6250750000000000000000000:ℚ) true))

private theorem packedTree8OK_packet1 : packedTree8_packet1.checkList model_packet1 ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true true).bisect 1 false true).bisect 1 true false).bisect 0 false true)=true := by
  decide +kernel

private def packedTree9_packet1 : ClippedChartTree 153 14 4 :=
  .split 0 false packedTree7_packet1 packedTree8_packet1

private theorem packedTree9OK_packet1 : packedTree9_packet1.checkList model_packet1 (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true true).bisect 1 false true).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree7OK_packet1,packedTree8OK_packet1⟩

private def packedTree10_packet1 : ClippedChartTree 153 14 4 :=
  .split 2 true
  (.split 0 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2723297267561495604506688961418714429463909574201493640481868408763781098588607560692337293102386466247240439366924886546843303926915507262748310938422211285645165218937202451528781003829508872328240525242370598828931946186652634374434068063760513 (-66298073541374036129759283/17615750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1684634620507019202149099772445261143909581967483241031513596631148270267280422770830287664702954627618091388618669486113423094801422938472950409980898700177214616582789938132757418179678357583164646538987385122497984095275662378811695401203548416 (-66551733846805819275609393/17615750000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1895644562361855664249081177930183649248867890150545262963774611130179935971000745115727606265608158999952931836550618614948446058630930783411212486002457342823216865194448648733010277888864376510765989225113667379542919113566280609826080561741953 (-734493458234668797769878393/193773250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2059197490136875771481386389834183984931361958011002309514022723730267306989305658179512217130715471015252028784216676359883178083481742860979902075467425268211359996343538696330426508400142382461422558310255449777135081985769439760506420313178241 (-726139971968579332829868813/193773250000000000000000000:ℚ) true))

private theorem packedTree10OK_packet1 : packedTree10_packet1.checkList model_packet1 ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true true).bisect 1 false true).bisect 1 true true).bisect 0 false false)=true := by
  decide +kernel

private def packedTree11_packet1 : ClippedChartTree 153 14 4 :=
  .split 2 true
  (.split 2 false
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2027743346038932033212944446967522066047625805218527458552063733169370094883296748456620898281738485109945036109346806597084539196933110933900403894262273556522241611126332112875146554228945146485387953257071169143554796657067979968254990166126854 (-736683185526203953832908611/193773250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1485038548169939762928296331531864609166204190950076072885705084104315866883408445049652272393628027547632418690637220437836891420722119431544546939697386159229363165390400315789893499289088588956237378853912217259853125775517264481564328156885255 (-183946618426920428248935171/48443312500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 980988829047773836699884218800500300129546710457228612314801585724713745360303789223074749472894943715852168336737771991860389637211623909054716340062568880520776803755121611607913191213557616723250128849689996399074472115967734537279440538792200 (-739817142411728878953436917/193773250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 357987801378042603694875305677524002212923474785285459707852867893552251259583988694604379111289551493991741527012833787808649549315311207992349900052802777846900778168024782192493907554689169971014979261825508484567836616990058262592440315662465 (-733668788742189006748360713/193773250000000000000000000:ℚ) true))

private theorem packedTree11OK_packet1 : packedTree11_packet1.checkList model_packet1 ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true true).bisect 1 false true).bisect 1 true true).bisect 0 false true)=true := by
  decide +kernel

private def packedTree12_packet1 : ClippedChartTree 153 14 4 :=
  .split 0 false packedTree10_packet1 packedTree11_packet1

private theorem packedTree12OK_packet1 : packedTree12_packet1.checkList model_packet1 (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true true).bisect 1 false true).bisect 1 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree10OK_packet1,packedTree11OK_packet1⟩

private def packedTree13_packet1 : ClippedChartTree 153 14 4 :=
  .split 1 true packedTree9_packet1 packedTree12_packet1

private theorem packedTree13OK_packet1 : packedTree13_packet1.checkList model_packet1 ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true true).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree9OK_packet1,packedTree12OK_packet1⟩

private def packedTree14_packet1 : ClippedChartTree 153 14 4 :=
  .split 1 false packedTree6_packet1 packedTree13_packet1

private theorem packedTree14OK_packet1 : packedTree14_packet1.checkList model_packet1 (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree6OK_packet1,packedTree13OK_packet1⟩

private theorem tree_checked_packet1 : tree_packet1.check model_packet1 (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true true)=true := by
  rw [show tree_packet1=packedTree14_packet1 from rfl]
  apply ClippedChartTree.check_of_checkList
  exact packedTree14OK_packet1

private theorem numeric310Signed330TailsG0S5CompactSplitPartTbjdlGrouped4Support16 (p : ℝ) (hL : (25003/8000 : ℝ)≤p) (hU : p≤(100211/32000 : ℝ)) (X : Matrix3)
    (chart : ChartFacts model_packet1.core.parameters p X model_packet1.core.orders model_packet1.core.signs)
    (mainPos : ∀ i,0<signedPair X model_packet1.core.signs i (model_packet1.core.orders i 0))
    (bank : ∀ j,(model_packet1.bank j).eval (chartPoint p X)≤(model_packet1.bank j).bound)
    (ranges : (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true true).Contains X model_packet1.core.orders model_packet1.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(25003/8000 : ℝ) by norm_num).trans_le hL
  have hCore : ChartReplayFacts model_packet1.core p (25003/8000:ℚ) (100211/32000:ℚ) (100211/68211:ℚ) supportGrid310SharedP100211D32000N64 X := by
    refine ⟨chart,pPositive,by norm_num,by norm_num,(by simpa using hL),(by simpa using hU),by norm_num,by norm_num,
      by norm_num,by decide,supportGridValid310SharedP100211D32000N64,support_checked_packet1,(fun j => Fin.elim0 j),mainPos,?_⟩
    simp only [model_packet1,asRow,Row.eval]
    simp
  exact tree_packet1.sound ⟨hCore,cap_checked_packet1,bank⟩ ranges tree_checked_packet1


end HlawkaSchatten.MiddlePrimal
end


open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalConstruction HlawkaSchatten.MiddlePrimal HlawkaSchatten.LinearCertificate HlawkaSchatten.DiagonalCutoff6

theorem solution :
  (∀ (p : ℝ) (hL : (25003/8000 : ℝ)≤p) (hU : p≤(100211/32000 : ℝ)) (X : Matrix3)
    (chart : ChartFacts (⟨(8006942047/7046300000:ℚ),(924517999917/387546500000:ℚ),(877/1250:ℚ),(1241486633507/5000000000000:ℚ),(1729199630963/10000000000000:ℚ)⟩ : ChartParameters) p X (![![0,1,2],![1,0,2],![2,0,1]] : Fin 3 → Fin 3 → Fin 3) (![![true,true,true],![true,true,false],![true,true,true]] : Fin 3 → Fin 3 → Bool))
    (mainPos : ∀ i,0<signedPair X (![![true,true,true],![true,true,false],![true,true,true]] : Fin 3 → Fin 3 → Bool) i ((![![0,1,2],![1,0,2],![2,0,1]] : Fin 3 → Fin 3 → Fin 3) i 0))
    (bank : ∀ j,((![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(3/100:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(3/100:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(3/100:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(1/4:ℚ),(-1:ℚ),(0:ℚ),(1/4:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 4 → HlawkaSchatten.LinearCertificate.Row 16) j).eval (chartPoint p X)≤((![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(3/100:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(3/100:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(3/100:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(1/4:ℚ),(-1:ℚ),(0:ℚ),(1/4:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 4 → HlawkaSchatten.LinearCertificate.Row 16) j).bound)
    (ranges : ((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).Contains X (![![0,1,2],![1,0,2],![2,0,1]] : Fin 3 → Fin 3 → Fin 3) (![![true,true,true],![true,true,false],![true,true,true]] : Fin 3 → Fin 3 → Bool)),
False) ∧
  (∀ (p : ℝ) (hL : (25003/8000 : ℝ)≤p) (hU : p≤(100211/32000 : ℝ)) (X : Matrix3)
    (chart : ChartFacts (⟨(8006942047/7046300000:ℚ),(924517999917/387546500000:ℚ),(877/1250:ℚ),(1241486633507/5000000000000:ℚ),(1729199630963/10000000000000:ℚ)⟩ : ChartParameters) p X (![![0,1,2],![1,0,2],![2,0,1]] : Fin 3 → Fin 3 → Fin 3) (![![true,true,true],![true,true,false],![true,true,true]] : Fin 3 → Fin 3 → Bool))
    (mainPos : ∀ i,0<signedPair X (![![true,true,true],![true,true,false],![true,true,true]] : Fin 3 → Fin 3 → Bool) i ((![![0,1,2],![1,0,2],![2,0,1]] : Fin 3 → Fin 3 → Fin 3) i 0))
    (bank : ∀ j,((![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(3/100:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(3/100:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(3/100:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(1/4:ℚ),(-1:ℚ),(0:ℚ),(1/4:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 4 → HlawkaSchatten.LinearCertificate.Row 16) j).eval (chartPoint p X)≤((![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(3/100:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(3/100:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(3/100:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(1/4:ℚ),(-1:ℚ),(0:ℚ),(1/4:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 4 → HlawkaSchatten.LinearCertificate.Row 16) j).bound)
    (ranges : (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true true).Contains X (![![0,1,2],![1,0,2],![2,0,1]] : Fin 3 → Fin 3 → Fin 3) (![![true,true,true],![true,true,false],![true,true,true]] : Fin 3 → Fin 3 → Bool)),
False) :=
  ⟨@HlawkaSchatten.MiddlePrimal.numeric310Signed330TailsG0S5CompactSplitPartTbjcGrouped4Support16, @HlawkaSchatten.MiddlePrimal.numeric310Signed330TailsG0S5CompactSplitPartTbjdlGrouped4Support16⟩

#print axioms solution
