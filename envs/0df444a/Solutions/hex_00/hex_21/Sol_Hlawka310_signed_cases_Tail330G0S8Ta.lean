-- Prove2me | solution 1 for Hlawka310.signed_cases_Tail330G0S8Ta
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-12-02T18:45:19.533261+00:00
-- url     : https://prove2.me/submissions/052f6a64-a128-49c5-a03b-02b35f00e843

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

private def gridExponents310SharedP12601D4000N128 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10114665625749, 10114665625752), (10229745385610, 10229745385613), (10345237572372, 10345237572375),
  (10461140498868, 10461140498871), (10577452497581, 10577452497584), (10694171920277, 10694171920280), (10811297137633, 10811297137636),
  (10928826538883, 10928826538886), (11046758531475, 11046758531478), (11165091540729, 11165091540732), (11283824009510, 11283824009513),
  (11402954397907, 11402954397910), (11522481182922, 11522481182925), (11642402858162, 11642402858165), (11762717933547, 11762717933550),
  (11883424935017, 11883424935020), (12004522404250, 12004522404253), (12126008898385, 12126008898388), (12247882989757, 12247882989760),
  (12370143265632, 12370143265635), (12492788327951, 12492788327954), (12615816793079, 12615816793082), (12739227291563, 12739227291566),
  (12863018467892, 12863018467895), (12987188980266, 12987188980269), (13111737500365, 13111737500368), (13236662713130, 13236662713133),
  (13361963316545, 13361963316548), (13487638021423, 13487638021426), (13613685551201, 13613685551204), (13740104641737, 13740104641740),
  (13866894041108, 13866894041111), (13994052509421, 13994052509424), (14121578818621, 14121578818624), (14249471752306, 14249471752309),
  (14377730105543, 14377730105546), (14506352684696, 14506352684699), (14635338307246, 14635338307249), (14764685801626, 14764685801629),
  (14894394007050, 14894394007053), (15024461773354, 15024461773357), (15154887960836, 15154887960839), (15285671440096, 15285671440099),
  (15416811091888, 15416811091891), (15548305806967, 15548305806970), (15680154485943, 15680154485946), (15812356039138, 15812356039141),
  (15944909386444, 15944909386447), (16077813457186, 16077813457189), (16211067189985, 16211067189988), (16344669532628, 16344669532631),
  (16478619441937, 16478619441940), (16612915883639, 16612915883642), (16747557832247, 16747557832250), (16882544270930, 16882544270933),
  (17017874191399, 17017874191402), (17153546593787, 17153546593790), (17289560486533, 17289560486536), (17425914886268, 17425914886271),
  (17562608817708, 17562608817711), (17699641313537, 17699641313540), (17837011414310, 17837011414313), (17974718168339, 17974718168342),
  (18112760631594, 18112760631597), (18251137867602, 18251137867605), (18389848947347, 18389848947350), (18528892949172, 18528892949175),
  (18668268958684, 18668268958687), (18807976068659, 18807976068662), (18948013378949, 18948013378952), (19088379996395, 19088379996398),
  (19229075034734, 19229075034737), (19370097614512, 19370097614515), (19511446863000, 19511446863003), (19653121914108, 19653121914111),
  (19795121908303, 19795121908306), (19937445992524, 19937445992527), (20080093320109, 20080093320112), (20223063050709, 20223063050712),
  (20366354350212, 20366354350215), (20509966390673, 20509966390676), (20653898350230, 20653898350233), (20798149413036, 20798149413039),
  (20942718769188, 20942718769191), (21087605614650, 21087605614653), (21232809151189, 21232809151192), (21378328586302, 21378328586305),
  (21524163133151, 21524163133154), (21670312010496, 21670312010499), (21816774442627, 21816774442630), (21963549659305, 21963549659308),
  (22110636895692, 22110636895695), (22258035392293, 22258035392296), (22405744394895, 22405744394898), (22553763154503, 22553763154506),
  (22702090927285, 22702090927288), (22850726974511, 22850726974514), (22999670562493, 22999670562496), (23148920962536, 23148920962539),
  (23298477450873, 23298477450876), (23448339308618, 23448339308621), (23598505821706, 23598505821709), (23748976280844, 23748976280847),
  (23899749981455, 23899749981458), (24050826223630, 24050826223633), (24202204312075, 24202204312078), (24353883556061, 24353883556064),
  (24505863269375, 24505863269378), (24658142770273, 24658142770276), (24810721381429, 24810721381432), (24963598429890, 24963598429893),
  (25116773247029, 25116773247032), (25270245168501, 25270245168504), (25424013534195, 25424013534198), (25578077688191, 25578077688194),
  (25732436978715, 25732436978718), (25887090758101, 25887090758104), (26042038382740, 26042038382743), (26197279213046, 26197279213049),
  (26352812613409, 26352812613412), (26508637952158, 26508637952161), (26664754601520, 26664754601523), (26821161937578, 26821161937581),
  (26977859340237, 26977859340240), (27134846193180, 27134846193183), (27292121883833, 27292121883836), (27449685803328, 27449685803331),
  (27607537346465, 27607537346468)
]

private def supportGrid310SharedP12601D4000N128 : PowerGrid 128 := ⟨fun i => gridExponents310SharedP12601D4000N128[i.val]!⟩

private theorem supportGridValid310SharedP12601D4000N128 : supportGrid310SharedP12601D4000N128.Valid (12601/8601:ℚ) (12601/8601:ℚ) := by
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

private def supportWords : Array ℕ := #[437640202776955807349109403440235649140564699672733537458454292041176663615511183861661870043233989145013955568372687487743881765924373030171238249594221179300452205654148061722416942694645857248659723227704695723931902349826376868613627348065872160142100580877079229807981522214928829798474023311378016288550312100505632621138384886716774365319159208456192734081951886553050957906681095607234055442403249192468848,
  340336936443627757586682851456927369274144545636918805179332378640760534918750266443957656174553969548950561346112767871609872401878428734716366641074579704133149641053014629514438287215402757160414005013948439624656435806474105019826274568864565771617375321786520319425593232831714077241862296062273266127077042859602349912031026042902510585247631771293836388853708420507564716857282980801072987349147892128948116,
  891243005264014267008799152754801900254056535665594417314314504590957288367292207135485322307197645285597436169564773026727787584368038602254162942535214646255259565517465443170285286000475542152809394864283954949317616085298496749092866313251797560911419063522619610304934177302136522689062207311961392893760909759443854039473489951772841871238261409037410012858482750094373539445605250591710158181988695281602920,
  462291205812900872298818770433702665956215687116748779781282381556269612044313164807429052648970228007411444889468063382198582233486634041118998908100758921369713442351519834185980146385622654673422828038417576066365540318649429833091182392915601165679464409227108594762195764650336718046948283426857254294177667247438790479364100986438686685539692244071056254764857339897646214632561082141372941881026336601705444,
  371406557491040135774701793510851954605763611680666285767723169346709530179128060974894964724761287610434638869383747982238195326004169811409019229326215101108664138520019023763409409389862377915717186273542389393059698483437727713069808397819877137910536188355665996973377928261563397532700801030609420355185024798558886414097755983643143395788836036809074994782031871990574328946364443745654884602037346423787154,
  524135171960403843392773520002615631623160764479473958448908739129555210804813591543745394281634863305298779847399687156418827551851204323628272347320125129268406764336900910110736254204448589997269646501171898922418807710311697364025616235823225416753857477204030278426241106746263123494782478434557944624976049949428627321466159033916260223327841950542706376541672152231982295526694367093048348140829930812637164,
  494765363401718079046227681384387346615810963538545893806402409278858637343235456191083509216703804284403305840398884585138051497806560521539639545131458612158313509968182640827335596885520327940935106855594867719933734853929586039835003186541301816536275017316220274899839815999262976039378249858509821343983624269987007762643411642273271731203370757298942203787017689096000033550121189386283373973318132917796086,
  566843603405749166731251736652219856830683953754664711987632705212380906828181322069794102847660412732518853978567980336826828974145334261513586258414526013377962245938639949547295525432102211710998918472550899329724935640973967159356166777565806663056815345764095296780225374397727102228876114629697691510966515529178181140109062781366787656734409536825107046886573051464371526313913006763521071715599714417651261,
  1136780313869795123486766128644490645436101087203192394934720299094925096161005262320504561030261872333506581061096788987587828496827530493348376218048066177301547221870693486832010227859248733618982800233679369660439798320606095975964706309842519638454181588180171891589118027211594734203044810715272284776076991598337464281059838856473623525121443577036819639756151920976698501124304255153058991388641861051399838,
  911408063216948102378690462227936723165418804931707547824846911432168316397491799382675404929006723192374443072116178296050356100116442475732968558471920550150567803305454372214862335175031622464965965386556852529795533050309258005863115853429204385634201857606229588042894533631143692422800420158042515773329970919396009869154583592240378449889358365806224686340705275646424285126360401480738418144984574395369083,
  870896990260549108134323269775286202886783463698456560060961065234469095200047486467750757874772634700267072436751828112207484580388518962492517139801127469323682054627290652488675753510261578567205364446920004120085827038784543766393359384631270901770498046111481402393552505643207484978152383314109276783566249904656762545393859447853021373358789873342285922446286053608480955922305989463998074007839646110345100,
  809445837459239687429932337364533257184275830432225900990087896805894742618196082320274596006456168074301055006808942181771053453596520531675191355230071568536507522854676784965637058837287249060241721396714092077353172585674193922686088871254253586112210547392643423052379927723342511886438465425244150937758936644014845801636370294726948614902072761099968203914908376454912325805573967230690668985623660607537850,
  705354559587075620480789507271953743880559807683471308159254340866114020614955680285217956256108227636579489160147104766305244325737527101387152721410179901124720560785818253104862227678916125913860456790263290073697014248901825957393556600768924112189676801350433890812953119092768620121123196454458342731858583781687101089342619904647584990477887305990345740749166646862480115940123990348136974582047576603454996,
  1069742174113556527086481892420340466525314063440683440925007074483825770404665237497170528213698071446851576450917857482105782116875767669298193505158062117306006272549335950441663935492618312496637307438486117721491811958740276457299354243819082615730394149230648235544154522423599745659902093791241790449188446583917239156571303465631253230729013053563164391919982920692569639414094665796329597827584804266069738,
  464589960367728585132182672953052072851814456642719936259467486101797647791793994822311845387215778196311090856017286532655937243588089187481291198014615241893306464234118692588417976496704014126236224433402356428397626486272479195377394142928718831681200565994217015597162581701814453534262137010811587758991012480346190067743941651075088268763616778172801659115950224000856382227116355883226745220269308810588299,
  122036790791277845352687208243020766301460033450916634303069278605134682131209494938634757049056026643035784069599597740703861283268996046810842376464446215]

private def model : ClippedChartReplay 128 246 16 4 where
  core := ⟨⟨(356362565951/311887900000:ℚ),(3693499958151/1559439500000:ℚ),(877/1250:ℚ),(1233278146161/5000000000000:ℚ),(1716003262087/10000000000000:ℚ)⟩,![![0,1,2],![1,0,2],![2,0,1]],![![true,true,true],![true,true,false],![true,true,true]],
    (fun j => decodeChartSupport supportGrid310SharedP12601D4000N128 (by decide) (12601/8601:ℚ) supportWords[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(2500000000123/2500000000000:ℚ),(810517/50000000:ℚ),(810517/50000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(608394238249/625000000000:ℚ),(6124361/50000000:ℚ),(803563/50000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(625000000749/625000000000:ℚ),(3467439/50000000:ℚ),(810517/50000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(608394238249/625000000000:ℚ),(6878087/100000000:ℚ),(6124361/50000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(625000000749/625000000000:ℚ),(3467439/50000000:ℚ),(3467439/50000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8226931533521/10000000000000:ℚ),(5299531/12500000:ℚ),(50543/781250:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(625000000749/625000000000:ℚ),(810517/50000000:ℚ),(3467439/50000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(608394238249/625000000000:ℚ),(6124361/50000000:ℚ),(6878087/100000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8757113833521/10000000000000:ℚ),(15896301/50000000:ℚ),(50543/781250:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(895820875177/1250000000000:ℚ),(52999893/100000000:ℚ),(2778723/50000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(8226931533521/10000000000000:ℚ),(50543/781250:ℚ),(5299531/12500000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(514183219499/625000000000:ℚ),(5849737/25000000:ℚ),(5299531/12500000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(7155375290813/10000000000000:ℚ),(14984243/50000000:ℚ),(40328391/100000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(727258187677/1250000000000:ℚ),(50688297/100000000:ℚ),(3599487/10000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(6637380040813/10000000000000:ℚ),(40328391/100000000:ℚ),(40328391/100000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(625000000749/625000000000:ℚ),(3467439/50000000:ℚ),(24665563/100000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(127968940089/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(127968940089/10000000000000:ℚ),(127968940089/10000000000000:ℚ)⟩,⟨(127968940089/10000000000000:ℚ),(127968940089/10000000000000:ℚ)⟩,⟨(127968940089/10000000000000:ℚ),(127968940089/10000000000000:ℚ)⟩],![⟨(127968940089/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1131233574859/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(127968940089/10000000000000:ℚ),(127968940089/10000000000000:ℚ)⟩,⟨(127968940089/10000000000000:ℚ),(127968940089/10000000000000:ℚ)⟩,⟨(127968940089/10000000000000:ℚ),(127968940089/10000000000000:ℚ)⟩,⟨(1131233574859/10000000000000:ℚ),(127968940089/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1131233574859/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(127968940089/10000000000000:ℚ),(127968940089/10000000000000:ℚ)⟩,⟨(127968940089/10000000000000:ℚ),(127968940089/10000000000000:ℚ)⟩,⟨(1131233574859/10000000000000:ℚ),(127968940089/10000000000000:ℚ)⟩],![⟨(127968940089/10000000000000:ℚ),(127968940089/10000000000000:ℚ)⟩,⟨(1131233574859/10000000000000:ℚ),(127968940089/10000000000000:ℚ)⟩,⟨(127968940089/10000000000000:ℚ),(127968940089/10000000000000:ℚ)⟩,⟨(1131233574859/10000000000000:ℚ),(1131233574859/10000000000000:ℚ)⟩,⟨(1131233574859/10000000000000:ℚ),(1131233574859/10000000000000:ℚ)⟩,⟨(1131233574859/10000000000000:ℚ),(1131233574859/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1131233574859/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1131233574859/10000000000000:ℚ),(1131233574859/10000000000000:ℚ)⟩,⟨(1131233574859/10000000000000:ℚ),(1131233574859/10000000000000:ℚ)⟩,⟨(1131233574859/10000000000000:ℚ),(1131233574859/10000000000000:ℚ)⟩],![⟨(1131233574859/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1131233574859/10000000000000:ℚ),(1131233574859/10000000000000:ℚ)⟩,⟨(1131233574859/10000000000000:ℚ),(1131233574859/10000000000000:ℚ)⟩,⟨(1131233574859/10000000000000:ℚ),(1131233574859/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1131233574859/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(127968940089/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(127968940089/10000000000000:ℚ),(127968940089/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(127968940089/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1131233574859/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(127968940089/10000000000000:ℚ),(127968940089/10000000000000:ℚ)⟩,⟨(1131233574859/10000000000000:ℚ),(1131233574859/10000000000000:ℚ)⟩,⟨(1131233574859/10000000000000:ℚ),(1131233574859/10000000000000:ℚ)⟩,⟨(1131233574859/10000000000000:ℚ),(1131233574859/10000000000000:ℚ)⟩],![⟨(1131233574859/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(4047517244699/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1131233574859/10000000000000:ℚ),(1131233574859/10000000000000:ℚ)⟩,⟨(1131233574859/10000000000000:ℚ),(1131233574859/10000000000000:ℚ)⟩,⟨(1131233574859/10000000000000:ℚ),(1131233574859/10000000000000:ℚ)⟩,⟨(4047517244699/10000000000000:ℚ),(1131233574859/10000000000000:ℚ)⟩],![⟨(4047517244699/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(4047517244699/10000000000000:ℚ),(1131233574859/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1131233574859/10000000000000:ℚ)⟩],![⟨(1131233574859/10000000000000:ℚ),(1131233574859/10000000000000:ℚ)⟩,⟨(1131233574859/10000000000000:ℚ),(1131233574859/10000000000000:ℚ)⟩,⟨(1131233574859/10000000000000:ℚ),(1131233574859/10000000000000:ℚ)⟩,⟨(1131233574859/10000000000000:ℚ),(1131233574859/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1131233574859/10000000000000:ℚ),(1131233574859/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1131233574859/10000000000000:ℚ)⟩,⟨(1131233574859/10000000000000:ℚ),(1131233574859/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1131233574859/10000000000000:ℚ),(1131233574859/10000000000000:ℚ)⟩,⟨(4047517244699/10000000000000:ℚ),(1131233574859/10000000000000:ℚ)⟩,⟨(1131233574859/10000000000000:ℚ),(1131233574859/10000000000000:ℚ)⟩,⟨(4047517244699/10000000000000:ℚ),(4047517244699/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(4047517244699/10000000000000:ℚ),(1131233574859/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1131233574859/10000000000000:ℚ)⟩,⟨(4047517244699/10000000000000:ℚ),(4047517244699/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1131233574859/10000000000000:ℚ),(1131233574859/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1131233574859/10000000000000:ℚ)⟩,⟨(1131233574859/10000000000000:ℚ),(1131233574859/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1131233574859/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1131233574859/10000000000000:ℚ),(1131233574859/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩]]
  bank := ![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(3/100:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(3/100:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(3/100:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(1/4:ℚ),(-1:ℚ),(0:ℚ),(1/4:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)]

private def tree : ClippedChartTree 246 16 4 :=
  .split 2 true
  (.split 1 true
  (.split 0 true
  (.split 2 false
  (.split 1 false
  (.split 0 true
  (.split 2 true
  (.split 1 true
  (.split 0 false
  (.split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3339885879335963516965920007795529145297875800858486105874393682713279884103224354397381842407710979349981455942572889084280960887167073265844186256952415593979671877373709755039312965689400455555091527982370956431777948266882440512030356985544960 (-46865676484405926470767743/12183121093750000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3335028595478649764055298287354122272026995644046248513834372143337022608424044990644296180046296380414997814457861200952078062540278499759364932968089490320660706243057311643266192726644280042695119782930968630233105250951277901959110852146036992 (-187190073074254791546193653/48732484375000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3340008560382756500571007103313386748222359294636341077472476140196006683730445881219473266652113163079965570958104122926417764246609614069345362336325518021157147932626854715783593268627064450530661505415041333054394649104802993994508031827050752 (-74987840577437737059243369/19492993750000000000000000:ℚ) true)))
  (.split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3339869339534538210860241980714804734970153955952858286455899219926158411540934719856886579945070794605671113565828057540157398702617885625118458558008227180082379078101587962719816675899164053725711000223353716323029670133103710973256784810926208 (-374923557261162736799650293/97464968750000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3335018645550863241344842534837335316737189920875438239214536840648843100986087081742227204357937498145083127178917653932957355403346357172686714907638858859085263652585366658944702069481116993525666636613742270308375211857624177862837526406299905 (-74875806192703582294522119/19492993750000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3339981367386397412481650641497437920645621194478996617664430444834650716789723830146122240038336593098540352249958171848541537261644887220899561047573800896739090174320412962028192387414060181536163087977106921451197870218291281368888460013121664 (-374936128193835680368349901/97464968750000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3324582577837053602620583632390108337551540024991918913392840592545358251686929612743891179276870631041877372724066606666362123078650820340121688350847691247637756704829542957172040629082325331125271943738672968934943492419321175435621727708053762 (-59713201827682169662989/15594395000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3343990198500989917554843862518593593292178928920880745810981949980619056713088644508304135839016924081326207120187895262140945668848176046272694089624434765384651326494619217635987503475895303225457417871539306403169561447417324338016635032371458 (-46923269952376946121645111/12183121093750000000000000:ℚ) true)))
  (.split 2 true
  (.split 1 true
  (.split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3339905701050742488648587675978883609927541696945641545523414897356347647781619818689547927188158612999224371987801181558508712494382908820422790595741419404714168779528514570681362148838552416560717974159240303061080746790795281484407517501870210 (-374927635208100169265224707/97464968750000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3333799883584734774102465416937082846357756761166289352446325347527166272173550018513057114876490112540034731772089462605727283117083439072613513074533924279998898317128502581671250922607347772692314530947379047180423721950743303115037727410319490 (-46780277992557212919815979/12183121093750000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3335597043709053052521760489900968223928253680644585465792577324198158584667506070688322562389364649761931002048330939553056243962855342094370321763846548611704491970375275316982704886754014560176622662527295184490526036717244033250687210373046402 (-29955517329619657229679/7797197500000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3330375311187892232935099107962496853351775598725819422666216780338289705245548280775062074345462368941179319280005045699649271672060347240149164723138402101242811144653078755274158963540371138753667036593345322843225279265067584117843461913641219 (-373857785294638304461973289/97464968750000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3312555146803746196708027530449979378559624816490919348123257851778090565115171239442435950082517637841988620273357002458535519345754543963862440169601685276975769498041115255585385517246617797018940485361199644332639124335992344460181851521687682 (-371857346349701948796501513/97464968750000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3330122082921031496305817010385687564617158824334131953270831851139946875485182915351730203854191809479920978630826906533775732055241310773395240423100775402801001655684078488134685981812147088403117252506475300658993826360939650104107043000021122 (-373829358147668612116570263/97464968750000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3347397736204710587162141055105759537870006222947786482639655585904042093930519321594675980275465012136025226078394214764228177524040067955283504762269834020806358643536317293064843199618100544674392709205209155521071840925517825525271760918216964 (-46971083495025680250307611/12183121093750000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3345636078047861805163208023528465104581489310420214093355559083473971760050008891798502513554603918223937439924456370845337278157889090482159422095103023837667771808394924211538628351520707467756251255081493363033927644928293235736632879652208900 (-187785455791661707517814819/48732484375000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3304080126506487457052956207066060606589382415344344761767054798834306088580279851015475952357031391291894165472370629161407687151342912153119443801485621274940458709130663339360966589804088797178390027987604326262851103017013866868999768781291649 (-46363247151378333967309077/12183121093750000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3311654079259640488794141211112499329262846886764670026138166252173728827891698134445320132624888630216350844513794484108996436774090372428202396372453807457941587709468883109591971142774993112459534649634905983456289218430431391046831164834119943 (-92939048415487667341812483/24366242187500000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2611699841243866779388508863701540651374555591200007353218114148471630408229239548650219362506182661564103590754095723093356697907089975098921595260991999038906523065135272039628387220373208262462291879972910047052683937460580648754703156395835655 (-5994924217627256251554499743/1559439500000000000000000000:ℚ) true))))))
  (.split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3269707111184413688800302068490216722576548853264959987123885790181085143178728005795569583619229168626690442252725569420703397999201565007540114211253813469327510916805489698919659023373989323187197112252387689253013474367713511664771947545567362 (-91761839035716758559897471/24366242187500000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3260822216374983886992497211551587499977743020303914184141169886295441382708946732144980074120504053628098422115749440808739753948726560473737632485957323273819128322202298924662908678983306319277997118030992139345776082645037317375306760441208961 (-91512493121968775908618557/24366242187500000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3285357826654049266862432319603101697271260033975721538499258137705744493448819753074600296869154487716805369589545882041888716994187101455965233092162873117852670942206725133960020432946242826098791428871491561992310513376908487572952686764994689 (-368804252707522194495284307/97464968750000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2456277749614871133621400212311066759310399845122448093241667641126313030059124500059126505970334834766023452088542909979272962906041869939247762922841104782556872567022376202104045462931802340259952144770030552856395392127685509443133850987421825 (-5986697225691403512726136293/1559439500000000000000000000:ℚ) true)))))
  (.split 2 false
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3327395359909679710354046765788356381241713936953285447165968457656835299805942437974065248413579444738638043766721135384700688260488437254442502702577811206934092677217312751431881875272115113624238276543386651830347983326864324301243247175860484 (-373523266155011649477187401/97464968750000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3227026557333844229576285766665170460639468744738749383410666821628223319660021713302842959933485827165072417047899938070809581172470249359310115863795715040381262064993642739809605802696144534661845703716780287758457387081162378158286377776398465 (-368334133346194096672809669/97464968750000000000000000:ℚ) true)))
  (.split 0 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3277475947078140311635828654530302253626390611073629636808613180105645234155693366467832118455287972640084389974064323431502491117981602136161452120303208845411567118025055535566755690882563666421336702491109913948408860020845732941457383377797380 (-91979866671992410022871279/24366242187500000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3331540911367077175795467464168948062288794204208436505234512071248996703635535849507121055392785480257228188173630335539525581402998148881957773711295192550740025201292493689556437683758996693141839100824732410084539954257319241462913186377093380 (-74797726778489823105257541/19492993750000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3265687652921818670576564152409731708041590754925636755081082790724575313470136283510855350566978517708610436246974728307162548850318969484290028812033331838685861076335149657026618682879132527961819351646860472298677989551248848789604325057634433 (-36659614740797819613590541/9746496875000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2616949860732504850809545088867654070748720172597361571106101137651438216396968828490553631848043206468909253310277227802114859406896937194688677278481985267301645718346638103500566607385957642144645573074083719338667881864854895862640189330112775 (-6009013582394283518845520247/1559439500000000000000000000:ℚ) true)))))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3261136446555133204435241436655285909689608011984058596117530034732013151300563053908730564986026198083484815803388089532150850490495241886284774407462747202271972446522371871097930182617051033299941663308813656886369462946207987676773230277419137 (-183042620324616393173378511/48732484375000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2350097798507712445014375340477746011165641426413885027502933278459618206530661720586284958085006178263528770366531970153050907176960673496663168136422315545369665637052644736083067856487663493609926003085755865946077086333985230259933105526997121 (-5982449018710199490496437321/1559439500000000000000000000:ℚ) true))))))
  (.split 2 false
  (.split 1 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3309660030381033216786593412617454896348707131422530962224421190611793837517914226230828251092319206559212666519047328675259700337361970394903959464760711270742994608117342900090711943487385061531828063344793207126464231965246372301455940071653636 (-371532349645114325880350001/97464968750000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3227674240329499931074822923787630744524385496704289316724797403373314486299664399360187308283624731412241198545817290410500476961073559925120362657867305236494145455709977344545923403065830963220823851591565659012684658115584558065619661133688961 (-181164437150997749200074753/48732484375000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3255901325911243458097376560529173289997527035440049227977639215536708991080036574339251265610163695237157776897730912002136760861146198262914159393872446796909041873844970230620906980780711336673091650371530415917995475841470301652053964839518337 (-365497568019101156290560987/97464968750000000000000000:ℚ) true)))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3346485364292386843696153185133528086423388892012833894876219073708453514566359390496126167017073927922593286630932970453955947722043677130128882425170959721765731638879271195937018453859634396391421906953992989172358843378742333236500840900489345 (-375666245802186253466611599/97464968750000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3147357303218314996338477340014033205752842087627072203549499966352273637519048246706217384001612189723350607520776562065087212679931744198460528302823025650213618031994683249540858427351869688257433905351434971170436305371914625696623984607903873 (-1494007025942101623430729017/389859875000000000000000000:ℚ) true))))

private theorem cap_checked : ∀ j,ClippedCapPowers.Valid (model.capPower j) (model.caps j) (100609/32000:ℚ) := by
  decide +kernel

private def supportIndex {n : ℕ} (start : ℕ) (bound : start+n≤246) (j : Fin n) :
    Fin 246 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le bound⟩

private theorem supportThrough32 : ∀ j : Fin 32,((model.core.support (supportIndex 0 (by decide) j)).witness).Valid supportGrid310SharedP12601D4000N128 (12601/8601:ℚ) := by
  have packed : ∀ j : Fin 32,((model.core.support (supportIndex 0 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem supportThrough64 : ∀ j : Fin 32,((model.core.support (supportIndex 32 (by decide) j)).witness).Valid supportGrid310SharedP12601D4000N128 (12601/8601:ℚ) := by
  have packed : ∀ j : Fin 32,((model.core.support (supportIndex 32 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem supportThrough96 : ∀ j : Fin 32,((model.core.support (supportIndex 64 (by decide) j)).witness).Valid supportGrid310SharedP12601D4000N128 (12601/8601:ℚ) := by
  have packed : ∀ j : Fin 32,((model.core.support (supportIndex 64 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem supportThrough128 : ∀ j : Fin 32,((model.core.support (supportIndex 96 (by decide) j)).witness).Valid supportGrid310SharedP12601D4000N128 (12601/8601:ℚ) := by
  have packed : ∀ j : Fin 32,((model.core.support (supportIndex 96 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem supportThrough160 : ∀ j : Fin 32,((model.core.support (supportIndex 128 (by decide) j)).witness).Valid supportGrid310SharedP12601D4000N128 (12601/8601:ℚ) := by
  have packed : ∀ j : Fin 32,((model.core.support (supportIndex 128 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem supportThrough192 : ∀ j : Fin 32,((model.core.support (supportIndex 160 (by decide) j)).witness).Valid supportGrid310SharedP12601D4000N128 (12601/8601:ℚ) := by
  have packed : ∀ j : Fin 32,((model.core.support (supportIndex 160 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem supportThrough224 : ∀ j : Fin 32,((model.core.support (supportIndex 192 (by decide) j)).witness).Valid supportGrid310SharedP12601D4000N128 (12601/8601:ℚ) := by
  have packed : ∀ j : Fin 32,((model.core.support (supportIndex 192 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem supportThrough246 : ∀ j : Fin 22,((model.core.support (supportIndex 224 (by decide) j)).witness).Valid supportGrid310SharedP12601D4000N128 (12601/8601:ℚ) := by
  have packed : ∀ j : Fin 22,((model.core.support (supportIndex 224 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem support_checked : ∀ j,((model.core.support j).witness).Valid supportGrid310SharedP12601D4000N128 (12601/8601:ℚ) := by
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
  by_cases h246 : j.val<246
  · let offset : Fin 22 := ⟨j.val-224,by omega⟩
    have atIndex : supportIndex 224 (by decide) offset=j := by
      apply Fin.ext
      change 224+(j.val-224)=j.val
      omega
    have valid := supportThrough246 offset
    rwa [atIndex] at valid
  omega

private def packedTree0 : ClippedChartTree 246 16 4 :=
  .split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3339885879335963516965920007795529145297875800858486105874393682713279884103224354397381842407710979349981455942572889084280960887167073265844186256952415593979671877373709755039312965689400455555091527982370956431777948266882440512030356985544960 (-46865676484405926470767743/12183121093750000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3335028595478649764055298287354122272026995644046248513834372143337022608424044990644296180046296380414997814457861200952078062540278499759364932968089490320660706243057311643266192726644280042695119782930968630233105250951277901959110852146036992 (-187190073074254791546193653/48732484375000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3340008560382756500571007103313386748222359294636341077472476140196006683730445881219473266652113163079965570958104122926417764246609614069345362336325518021157147932626854715783593268627064450530661505415041333054394649104802993994508031827050752 (-74987840577437737059243369/19492993750000000000000000:ℚ) true))

private theorem packedTree0OK : packedTree0.checkList model (((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false)=true := by
  decide +kernel

private def packedTree1 : ClippedChartTree 246 16 4 :=
  .split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3339869339534538210860241980714804734970153955952858286455899219926158411540934719856886579945070794605671113565828057540157398702617885625118458558008227180082379078101587962719816675899164053725711000223353716323029670133103710973256784810926208 (-374923557261162736799650293/97464968750000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3335018645550863241344842534837335316737189920875438239214536840648843100986087081742227204357937498145083127178917653932957355403346357172686714907638858859085263652585366658944702069481116993525666636613742270308375211857624177862837526406299905 (-74875806192703582294522119/19492993750000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3339981367386397412481650641497437920645621194478996617664430444834650716789723830146122240038336593098540352249958171848541537261644887220899561047573800896739090174320412962028192387414060181536163087977106921451197870218291281368888460013121664 (-374936128193835680368349901/97464968750000000000000000:ℚ) true))

private theorem packedTree1OK : packedTree1.checkList model (((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false true)=true := by
  decide +kernel

private def packedTree2 : ClippedChartTree 246 16 4 :=
  .split 0 false packedTree0 packedTree1

private theorem packedTree2OK : packedTree2.checkList model ((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree0OK,packedTree1OK⟩

private def packedTree3 : ClippedChartTree 246 16 4 :=
  .leaf (decodeClippedLeaf 16 3324582577837053602620583632390108337551540024991918913392840592545358251686929612743891179276870631041877372724066606666362123078650820340121688350847691247637756704829542957172040629082325331125271943738672968934943492419321175435621727708053762 (-59713201827682169662989/15594395000000000000000:ℚ) true)

private theorem packedTree3OK : packedTree3.checkList model ((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree4 : ClippedChartTree 246 16 4 :=
  .split 1 true packedTree2 packedTree3

private theorem packedTree4OK : packedTree4.checkList model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree2OK,packedTree3OK⟩

private def packedTree5 : ClippedChartTree 246 16 4 :=
  .leaf (decodeClippedLeaf 16 3343990198500989917554843862518593593292178928920880745810981949980619056713088644508304135839016924081326207120187895262140945668848176046272694089624434765384651326494619217635987503475895303225457417871539306403169561447417324338016635032371458 (-46923269952376946121645111/12183121093750000000000000:ℚ) true)

private theorem packedTree5OK : packedTree5.checkList model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree6 : ClippedChartTree 246 16 4 :=
  .split 2 true packedTree4 packedTree5

private theorem packedTree6OK : packedTree6.checkList model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree4OK,packedTree5OK⟩

private def packedTree7 : ClippedChartTree 246 16 4 :=
  .split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3339905701050742488648587675978883609927541696945641545523414897356347647781619818689547927188158612999224371987801181558508712494382908820422790595741419404714168779528514570681362148838552416560717974159240303061080746790795281484407517501870210 (-374927635208100169265224707/97464968750000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3333799883584734774102465416937082846357756761166289352446325347527166272173550018513057114876490112540034731772089462605727283117083439072613513074533924279998898317128502581671250922607347772692314530947379047180423721950743303115037727410319490 (-46780277992557212919815979/12183121093750000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3335597043709053052521760489900968223928253680644585465792577324198158584667506070688322562389364649761931002048330939553056243962855342094370321763846548611704491970375275316982704886754014560176622662527295184490526036717244033250687210373046402 (-29955517329619657229679/7797197500000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3330375311187892232935099107962496853351775598725819422666216780338289705245548280775062074345462368941179319280005045699649271672060347240149164723138402101242811144653078755274158963540371138753667036593345322843225279265067584117843461913641219 (-373857785294638304461973289/97464968750000000000000000:ℚ) true)))

private theorem packedTree7OK : packedTree7.checkList model ((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 true true).bisect 2 true false).bisect 1 true false)=true := by
  decide +kernel

private def packedTree8 : ClippedChartTree 246 16 4 :=
  .leaf (decodeClippedLeaf 16 3312555146803746196708027530449979378559624816490919348123257851778090565115171239442435950082517637841988620273357002458535519345754543963862440169601685276975769498041115255585385517246617797018940485361199644332639124335992344460181851521687682 (-371857346349701948796501513/97464968750000000000000000:ℚ) true)

private theorem packedTree8OK : packedTree8.checkList model ((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 true true).bisect 2 true false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree9 : ClippedChartTree 246 16 4 :=
  .split 1 true packedTree7 packedTree8

private theorem packedTree9OK : packedTree9.checkList model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 true true).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree7OK,packedTree8OK⟩

private def packedTree10 : ClippedChartTree 246 16 4 :=
  .leaf (decodeClippedLeaf 16 3330122082921031496305817010385687564617158824334131953270831851139946875485182915351730203854191809479920978630826906533775732055241310773395240423100775402801001655684078488134685981812147088403117252506475300658993826360939650104107043000021122 (-373829358147668612116570263/97464968750000000000000000:ℚ) true)

private theorem packedTree10OK : packedTree10.checkList model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 true true).bisect 2 true true)=true := by
  decide +kernel

private def packedTree11 : ClippedChartTree 246 16 4 :=
  .split 2 true packedTree9 packedTree10

private theorem packedTree11OK : packedTree11.checkList model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree9OK,packedTree10OK⟩

private def packedTree12 : ClippedChartTree 246 16 4 :=
  .split 0 true packedTree6 packedTree11

private theorem packedTree12OK : packedTree12.checkList model (((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree6OK,packedTree11OK⟩

private def packedTree13 : ClippedChartTree 246 16 4 :=
  .leaf (decodeClippedLeaf 16 3347397736204710587162141055105759537870006222947786482639655585904042093930519321594675980275465012136025226078394214764228177524040067955283504762269834020806358643536317293064843199618100544674392709205209155521071840925517825525271760918216964 (-46971083495025680250307611/12183121093750000000000000:ℚ) true)

private theorem packedTree13OK : packedTree13.checkList model (((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false true)=true := by
  decide +kernel

private def packedTree14 : ClippedChartTree 246 16 4 :=
  .split 1 false packedTree12 packedTree13

private theorem packedTree14OK : packedTree14.checkList model ((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree12OK,packedTree13OK⟩

private def packedTree15 : ClippedChartTree 246 16 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 3345636078047861805163208023528465104581489310420214093355559083473971760050008891798502513554603918223937439924456370845337278157889090482159422095103023837667771808394924211538628351520707467756251255081493363033927644928293235736632879652208900 (-187785455791661707517814819/48732484375000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3304080126506487457052956207066060606589382415344344761767054798834306088580279851015475952357031391291894165472370629161407687151342912153119443801485621274940458709130663339360966589804088797178390027987604326262851103017013866868999768781291649 (-46363247151378333967309077/12183121093750000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3311654079259640488794141211112499329262846886764670026138166252173728827891698134445320132624888630216350844513794484108996436774090372428202396372453807457941587709468883109591971142774993112459534649634905983456289218430431391046831164834119943 (-92939048415487667341812483/24366242187500000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2611699841243866779388508863701540651374555591200007353218114148471630408229239548650219362506182661564103590754095723093356697907089975098921595260991999038906523065135272039628387220373208262462291879972910047052683937460580648754703156395835655 (-5994924217627256251554499743/1559439500000000000000000000:ℚ) true))))

private theorem packedTree15OK : packedTree15.checkList model ((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false true)=true := by
  decide +kernel

private def packedTree16 : ClippedChartTree 246 16 4 :=
  .split 2 false packedTree14 packedTree15

private theorem packedTree16OK : packedTree16.checkList model (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree14OK,packedTree15OK⟩

private def packedTree17 : ClippedChartTree 246 16 4 :=
  .split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3269707111184413688800302068490216722576548853264959987123885790181085143178728005795569583619229168626690442252725569420703397999201565007540114211253813469327510916805489698919659023373989323187197112252387689253013474367713511664771947545567362 (-91761839035716758559897471/24366242187500000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3260822216374983886992497211551587499977743020303914184141169886295441382708946732144980074120504053628098422115749440808739753948726560473737632485957323273819128322202298924662908678983306319277997118030992139345776082645037317375306760441208961 (-91512493121968775908618557/24366242187500000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3285357826654049266862432319603101697271260033975721538499258137705744493448819753074600296869154487716805369589545882041888716994187101455965233092162873117852670942206725133960020432946242826098791428871491561992310513376908487572952686764994689 (-368804252707522194495284307/97464968750000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2456277749614871133621400212311066759310399845122448093241667641126313030059124500059126505970334834766023452088542909979272962906041869939247762922841104782556872567022376202104045462931802340259952144770030552856395392127685509443133850987421825 (-5986697225691403512726136293/1559439500000000000000000000:ℚ) true)))

private theorem packedTree17OK : packedTree17.checkList model (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 true true)=true := by
  decide +kernel

private def packedTree18 : ClippedChartTree 246 16 4 :=
  .split 0 true packedTree16 packedTree17

private theorem packedTree18OK : packedTree18.checkList model ((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree16OK,packedTree17OK⟩

private def packedTree19 : ClippedChartTree 246 16 4 :=
  .split 0 true
  (.leaf (decodeClippedLeaf 16 3327395359909679710354046765788356381241713936953285447165968457656835299805942437974065248413579444738638043766721135384700688260488437254442502702577811206934092677217312751431881875272115113624238276543386651830347983326864324301243247175860484 (-373523266155011649477187401/97464968750000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3227026557333844229576285766665170460639468744738749383410666821628223319660021713302842959933485827165072417047899938070809581172470249359310115863795715040381262064993642739809605802696144534661845703716780287758457387081162378158286377776398465 (-368334133346194096672809669/97464968750000000000000000:ℚ) true))

private theorem packedTree19OK : packedTree19.checkList model (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true true).bisect 2 false false)=true := by
  decide +kernel

private def packedTree20 : ClippedChartTree 246 16 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 3277475947078140311635828654530302253626390611073629636808613180105645234155693366467832118455287972640084389974064323431502491117981602136161452120303208845411567118025055535566755690882563666421336702491109913948408860020845732941457383377797380 (-91979866671992410022871279/24366242187500000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3331540911367077175795467464168948062288794204208436505234512071248996703635535849507121055392785480257228188173630335539525581402998148881957773711295192550740025201292493689556437683758996693141839100824732410084539954257319241462913186377093380 (-74797726778489823105257541/19492993750000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3265687652921818670576564152409731708041590754925636755081082790724575313470136283510855350566978517708610436246974728307162548850318969484290028812033331838685861076335149657026618682879132527961819351646860472298677989551248848789604325057634433 (-36659614740797819613590541/9746496875000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2616949860732504850809545088867654070748720172597361571106101137651438216396968828490553631848043206468909253310277227802114859406896937194688677278481985267301645718346638103500566607385957642144645573074083719338667881864854895862640189330112775 (-6009013582394283518845520247/1559439500000000000000000000:ℚ) true))))

private theorem packedTree20OK : packedTree20.checkList model ((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true true).bisect 2 false true).bisect 0 true false)=true := by
  decide +kernel

private def packedTree21 : ClippedChartTree 246 16 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 3261136446555133204435241436655285909689608011984058596117530034732013151300563053908730564986026198083484815803388089532150850490495241886284774407462747202271972446522371871097930182617051033299941663308813656886369462946207987676773230277419137 (-183042620324616393173378511/48732484375000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2350097798507712445014375340477746011165641426413885027502933278459618206530661720586284958085006178263528770366531970153050907176960673496663168136422315545369665637052644736083067856487663493609926003085755865946077086333985230259933105526997121 (-5982449018710199490496437321/1559439500000000000000000000:ℚ) true))

private theorem packedTree21OK : packedTree21.checkList model ((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true true).bisect 2 false true).bisect 0 true true)=true := by
  decide +kernel

private def packedTree22 : ClippedChartTree 246 16 4 :=
  .split 0 true packedTree20 packedTree21

private theorem packedTree22OK : packedTree22.checkList model (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true true).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree20OK,packedTree21OK⟩

private def packedTree23 : ClippedChartTree 246 16 4 :=
  .split 2 false packedTree19 packedTree22

private theorem packedTree23OK : packedTree23.checkList model ((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree19OK,packedTree22OK⟩

private def packedTree24 : ClippedChartTree 246 16 4 :=
  .split 1 true packedTree18 packedTree23

private theorem packedTree24OK : packedTree24.checkList model (((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree18OK,packedTree23OK⟩

private def packedTree25 : ClippedChartTree 246 16 4 :=
  .split 1 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3309660030381033216786593412617454896348707131422530962224421190611793837517914226230828251092319206559212666519047328675259700337361970394903959464760711270742994608117342900090711943487385061531828063344793207126464231965246372301455940071653636 (-371532349645114325880350001/97464968750000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3227674240329499931074822923787630744524385496704289316724797403373314486299664399360187308283624731412241198545817290410500476961073559925120362657867305236494145455709977344545923403065830963220823851591565659012684658115584558065619661133688961 (-181164437150997749200074753/48732484375000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3255901325911243458097376560529173289997527035440049227977639215536708991080036574339251265610163695237157776897730912002136760861146198262914159393872446796909041873844970230620906980780711336673091650371530415917995475841470301652053964839518337 (-365497568019101156290560987/97464968750000000000000000:ℚ) true))

private theorem packedTree25OK : packedTree25.checkList model ((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true true).bisect 2 false false)=true := by
  decide +kernel

private def packedTree26 : ClippedChartTree 246 16 4 :=
  .split 0 true
  (.leaf (decodeClippedLeaf 16 3346485364292386843696153185133528086423388892012833894876219073708453514566359390496126167017073927922593286630932970453955947722043677130128882425170959721765731638879271195937018453859634396391421906953992989172358843378742333236500840900489345 (-375666245802186253466611599/97464968750000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3147357303218314996338477340014033205752842087627072203549499966352273637519048246706217384001612189723350607520776562065087212679931744198460528302823025650213618031994683249540858427351869688257433905351434971170436305371914625696623984607903873 (-1494007025942101623430729017/389859875000000000000000000:ℚ) true))

private theorem packedTree26OK : packedTree26.checkList model ((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true true).bisect 2 false true)=true := by
  decide +kernel

private def packedTree27 : ClippedChartTree 246 16 4 :=
  .split 2 false packedTree25 packedTree26

private theorem packedTree27OK : packedTree27.checkList model (((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree25OK,packedTree26OK⟩

private def packedTree28 : ClippedChartTree 246 16 4 :=
  .split 2 true packedTree24 packedTree27

private theorem packedTree28OK : packedTree28.checkList model ((tailRatioRanges (1:ℚ)).bisect 0 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree24OK,packedTree27OK⟩

private theorem tree_checked : tree.check model ((tailRatioRanges (1:ℚ)).bisect 0 false false)=true := by
  rw [show tree=packedTree28 from rfl]
  apply ClippedChartTree.check_of_checkList
  exact packedTree28OK

private theorem numeric310Signed330TailsG0S8CompactSplitPartTaGrouped4Support16 (p : ℝ) (hL : (100609/32000 : ℝ)≤p) (hU : p≤(12601/4000 : ℝ)) (X : Matrix3)
    (chart : ChartFacts model.core.parameters p X model.core.orders model.core.signs)
    (mainPos : ∀ i,0<signedPair X model.core.signs i (model.core.orders i 0))
    (bank : ∀ j,(model.bank j).eval (chartPoint p X)≤(model.bank j).bound)
    (ranges : ((tailRatioRanges (1:ℚ)).bisect 0 false false).Contains X model.core.orders model.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(100609/32000 : ℝ) by norm_num).trans_le hL
  have hCore : ChartReplayFacts model.core p (100609/32000:ℚ) (12601/4000:ℚ) (12601/8601:ℚ) supportGrid310SharedP12601D4000N128 X := by
    refine ⟨chart,pPositive,by norm_num,by norm_num,(by simpa using hL),(by simpa using hU),by norm_num,by norm_num,
      by norm_num,by decide,supportGridValid310SharedP12601D4000N128,support_checked,(fun j => Fin.elim0 j),mainPos,?_⟩
    simp only [model,asRow,Row.eval]
    simp
  exact tree.sound ⟨hCore,cap_checked,bank⟩ ranges tree_checked


end HlawkaSchatten.MiddlePrimal
end


open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalConstruction HlawkaSchatten.MiddlePrimal HlawkaSchatten.LinearCertificate HlawkaSchatten.DiagonalCutoff6

theorem solution :
  (∀ (p : ℝ) (hL : (100609/32000 : ℝ)≤p) (hU : p≤(12601/4000 : ℝ)) (X : Matrix3)
    (chart : ChartFacts (⟨(356362565951/311887900000:ℚ),(3693499958151/1559439500000:ℚ),(877/1250:ℚ),(1233278146161/5000000000000:ℚ),(1716003262087/10000000000000:ℚ)⟩ : ChartParameters) p X (![![0,1,2],![1,0,2],![2,0,1]] : Fin 3 → Fin 3 → Fin 3) (![![true,true,true],![true,true,false],![true,true,true]] : Fin 3 → Fin 3 → Bool))
    (mainPos : ∀ i,0<signedPair X (![![true,true,true],![true,true,false],![true,true,true]] : Fin 3 → Fin 3 → Bool) i ((![![0,1,2],![1,0,2],![2,0,1]] : Fin 3 → Fin 3 → Fin 3) i 0))
    (bank : ∀ j,((![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(3/100:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(3/100:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(3/100:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(1/4:ℚ),(-1:ℚ),(0:ℚ),(1/4:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 4 → HlawkaSchatten.LinearCertificate.Row 16) j).eval (chartPoint p X)≤((![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(3/100:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(3/100:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(3/100:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(1/4:ℚ),(-1:ℚ),(0:ℚ),(1/4:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 4 → HlawkaSchatten.LinearCertificate.Row 16) j).bound)
    (ranges : ((tailRatioRanges (1:ℚ)).bisect 0 false false).Contains X (![![0,1,2],![1,0,2],![2,0,1]] : Fin 3 → Fin 3 → Fin 3) (![![true,true,true],![true,true,false],![true,true,true]] : Fin 3 → Fin 3 → Bool)),
False) :=
  @HlawkaSchatten.MiddlePrimal.numeric310Signed330TailsG0S8CompactSplitPartTaGrouped4Support16

#print axioms solution
