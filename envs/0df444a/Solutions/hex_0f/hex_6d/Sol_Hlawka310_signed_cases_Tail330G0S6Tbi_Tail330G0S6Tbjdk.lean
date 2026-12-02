-- Prove2me | solution 1 for Hlawka310.signed_cases_Tail330G0S6Tbi_Tail330G0S6Tbjdk
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-12-02T18:05:26.247265+00:00
-- url     : https://prove2.me/submissions/0dd97090-a244-4023-a1e0-9f4cb5432945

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

private def gridExponents310SharedP10041D3200N128 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10114878601271, 10114878601274), (10230174524075, 10230174524078), (10345886056745, 10345886056748),
  (10462011507674, 10462011507677), (10578549204925, 10578549204928), (10695497495857, 10695497495860), (10812854746760, 10812854746763),
  (10930619342501, 10930619342504), (11048789686172, 11048789686175), (11167364198759, 11167364198762), (11286341318810, 11286341318813),
  (11405719502113, 11405719502116), (11525497221388, 11525497221391), (11645672965977, 11645672965980), (11766245241551, 11766245241554),
  (11887212569821, 11887212569824), (12008573488251, 12008573488254), (12130326549787, 12130326549790), (12252470322585, 12252470322588),
  (12375003389750, 12375003389753), (12497924349081, 12497924349084), (12621231812817, 12621231812820), (12744924407398, 12744924407401),
  (12869000773221, 12869000773224), (12993459564412, 12993459564415), (13118299448596, 13118299448599), (13243519106673, 13243519106676),
  (13369117232606, 13369117232609), (13495092533202, 13495092533205), (13621443727912, 13621443727915), (13748169548620, 13748169548623),
  (13875268739451, 13875268739454), (14002740056574, 14002740056577), (14130582268013, 14130582268016), (14258794153462, 14258794153465),
  (14387374504101, 14387374504104), (14516322122423, 14516322122426), (14645635822055, 14645635822058), (14775314427591, 14775314427594),
  (14905356774425, 14905356774428), (15035761708587, 15035761708590), (15166528086586, 15166528086589), (15297654775249, 15297654775252),
  (15429140651573, 15429140651576), (15560984602573, 15560984602576), (15693185525132, 15693185525135), (15825742325864, 15825742325867),
  (15958653920968, 15958653920971), (16091919236089, 16091919236092), (16225537206188, 16225537206191), (16359506775404, 16359506775407),
  (16493826896927, 16493826896930), (16628496532870, 16628496532873), (16763514654142, 16763514654145), (16898880240329, 16898880240332),
  (17034592279570, 17034592279573), (17170649768443, 17170649768446), (17307051711845, 17307051711848), (17443797122883, 17443797122886),
  (17580885022759, 17580885022762), (17718314440663, 17718314440666), (17856084413667, 17856084413670), (17994193986615, 17994193986618),
  (18132642212025, 18132642212028), (18271428149985, 18271428149988), (18410550868055, 18410550868058), (18550009441166, 18550009441169),
  (18689802951529, 18689802951532), (18829930488538, 18829930488541), (18970391148678, 18970391148681), (19111184035433, 19111184035436),
  (19252308259201, 19252308259204), (19393762937201, 19393762937204), (19535547193390, 19535547193393), (19677660158378, 19677660158381),
  (19820100969344, 19820100969347), (19962868769956, 19962868769959), (20105962710290, 20105962710293), (20249381946751, 20249381946754),
  (20393125641995, 20393125641998), (20537192964853, 20537192964856), (20681583090257, 20681583090260), (20826295199166, 20826295199169),
  (20971328478493, 20971328478496), (21116682121034, 21116682121037), (21262355325399, 21262355325402), (21408347295940, 21408347295943),
  (21554657242689, 21554657242692), (21701284381284, 21701284381287), (21848227932912, 21848227932915), (21995487124235, 21995487124238),
  (22143061187335, 22143061187338), (22290949359646, 22290949359649), (22439150883897, 22439150883900), (22587665008047, 22587665008050),
  (22736490985228, 22736490985231), (22885628073688, 22885628073691), (23035075536729, 23035075536732), (23184832642655, 23184832642658),
  (23334898664713, 23334898664716), (23485272881039, 23485272881042), (23635954574604, 23635954574607), (23786943033162, 23786943033165),
  (23938237549195, 23938237549198), (24089837419862, 24089837419865), (24241741946949, 24241741946952), (24393950436820, 24393950436823),
  (24546462200364, 24546462200367), (24699276552950, 24699276552953), (24852392814376, 24852392814379), (25005810308827, 25005810308830),
  (25159528364820, 25159528364823), (25313546315167, 25313546315170), (25467863496924, 25467863496927), (25622479251351, 25622479251354),
  (25777392923862, 25777392923865), (25932603863988, 25932603863991), (26088111425332, 26088111425335), (26243914965526, 26243914965529),
  (26400013846192, 26400013846195), (26556407432898, 26556407432901), (26713095095121, 26713095095124), (26870076206206, 26870076206209),
  (27027350143327, 27027350143330), (27184916287448, 27184916287451), (27342774023286, 27342774023289), (27500922739273, 27500922739276),
  (27659361827520, 27659361827523)
]

private def supportGrid310SharedP10041D3200N128 : PowerGrid 128 := ⟨fun i => gridExponents310SharedP10041D3200N128[i.val]!⟩

private theorem supportGridValid310SharedP10041D3200N128 : supportGrid310SharedP10041D3200N128.Valid (10041/6841:ℚ) (10041/6841:ℚ) := by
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

private def supportWords_packet0 : Array ℕ := #[1048508023039931823399665717680144720808922276488889934695633688709457223311472059769158623735547439504384056420933810822345065861436451664761348686886623609010756356423209415713586997998809363708943181930692937337729492436923546137190745128526012809963834125725037288953396858582107526926740744778917649415108289551590146060957369427489715485783305614836808858876057540104916129862181960682825181361031081862900845,
  1170164012348019428550284011733102492437246708325581081003050750022635848825211887099770562722063418753750044326768958082025984980055375596008208620475545009569042050435947592630464293074476677603660629221583540678048421261956379604001203699040844901440302204546673284065122002514232450039233287318448823757583359589257810986853293054218020550558939805253468011947434942797729038268008957650288063567277698232198088,
  1175640221075503537553482582477916436000796642152071513315204410175060035712711626121777983582100027392981422886161369855433008612602390510399430708659565360667130501204945405824054671720241052637095193246429769107842662404468145387393056851662890032812812047413886126656952544002753302304481709264985334856965486565683703512537196864831606857302950502800186631926512518260676496060668113539460619115043351056815550,
  938223296669487601168359720674553712909785738547082096157794951832342779186925343872706498068176306047691948932707873928942445463601510755259085283002464561972816425928634864144005975806664360611631726102240303339323843599972797051018491075936310523299942302627159353134677280114102487835444814028794626320130214482344895553606444552616598425058285723222948214969359351223584012628159463042571258514153323787991188,
  769853458531801411243506491883164315933011682552780398192653898469316120738192914005186048594391729586966349572501854766653772892244519994397326261852377473628719682974181255523719891810527693929895737956698895604186685942629463218602612339113310090499798752137310023443809212227636838404147421683886851034685562892293235604402135987678194699468703575976887972817043995639262708209195115155291339154837322214105076,
  613053356948936439213139967259836631344075165691639713869824487846205594764959493653158142463708777512137396681536980166114184315908425590003295714343738412534139496428106035577590891919072830572681613742180585483113593149876646230115198015332204596588254045198341665378224625581968264395102094303310086189081936428485323484040508886578791651960994987183417460332215231847269539356794454560662171069281817909452650,
  986609789900970255798513284562483987076381011045494750510442191502879005322779451408112174340324193437900569126040614469214461959391427316355847311830041707822546965639909431300521140700975063172730925939760324880003961934087890775395020168945582842660716130325784037119228861650218852838876896346968549990195399045648570999536176408457839278647889107352635010659964948988726323007790467778251932107516820132888506,
  860795495540039060157405196208719634915855496760294886074123893288851702004109156087405826755519822350339773025265626795678277711198027972151459012502585052858951139190245938362478250537828652872130269238107135517993398170686547578747442350051723566356278853180666169738149885974929508637602522661600853996609401595473565108996831154387320805093948885460096938816519255938324430843748224682462411793311089850529756,
  440268859081553189604449586874148741858443515152476470167469204027059753044040151835376423394423351931736494697069432823021590871734996636845091246934785231551828877621043550570346619218423098631079831640163441334583408582189205249784551741799765536054289657953462731000339536191103459771562175413512290262309159432651072129194243578759505408361922363608512440814977123835957339032221691854549095484140207138544855,
  880155130748886971380993696852827677861435791207120638772408683240406103914153750425397304367847871806961813495197210892093031084364908614317924350275959060118818261866877087850240106671706729639924371412921633257495699972561413431171327427580402229492107927147709953818555075837872778881221595206185211044597422421445568295789787814844630117698209159691149462215565176520495798070965360998941659474561647975786844,
  831952495564552144138854933246678356261285559469766181618083538869696555355846236191806786208197023132051938923600845201344191008544300017321698079714915212061381153890073213754194807216246890349353380538726814194595086754991740985780054003550246074564855337854363507535937624174576953347510741720406351244657892757449748061826695487202458213038373034174655079603797201053149848469323779266698435593225015196160996,
  70082342067125645984554332977171477682108544514138326633968052524233273802742329220258379947615996608334927778671401179272266749251247240369947043719824448585827159713329503306281167110398322417945835894529799909064040525364617105794318103125657297653389894161116646967651039038854951782832756648803947462074081728275327929728983056708968932815670886666195062293]

private def model_packet0 : ClippedChartReplay 128 190 15 4 where
  core := ⟨⟨(353657822029/310654100000:ℚ),(3696547985829/1553270500000:ℚ),(877/1250:ℚ),(1238738401323/5000000000000:ℚ),(1724778898959/10000000000000:ℚ)⟩,![![0,1,2],![1,0,2],![2,0,1]],![![true,true,true],![true,true,false],![true,true,true]],
    (fun j => decodeChartSupport supportGrid310SharedP10041D3200N128 (by decide) (10041/6841:ℚ) supportWords_packet0[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(4112313101323/5000000000000:ℚ),(21264253/50000000:ℚ),(6547173/100000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(702103/10000000:ℚ),(702103/10000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(4112313101323/5000000000000:ℚ),(6547173/100000000:ℚ),(21264253/50000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8753118448317/10000000000000:ℚ),(31958661/100000000:ℚ),(6547173/100000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(3583820851323/5000000000000:ℚ),(53098351/100000000:ℚ),(5625461/100000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(1658550709513/2500000000000:ℚ),(40442073/100000000:ℚ),(40442073/100000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(7666886435671/10000000000000:ℚ),(30115237/100000000:ℚ),(30115237/100000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(3/4:ℚ),(1:ℚ)⟩,⟨(1575975273243/2500000000000:ℚ),(6598609/25000000:ℚ),(50768909/100000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(1575975273243/2500000000000:ℚ),(50768909/100000000:ℚ),(6598609/25000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(3/4:ℚ),(1:ℚ)⟩,⟨(5219758622757/10000000000000:ℚ),(45809289/100000000:ℚ),(45809289/100000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(1787636159513/2500000000000:ℚ),(30115237/100000000:ℚ),(40442073/100000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(5000000001323/5000000000000:ℚ),(702103/10000000:ℚ),(1548423/6250000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(4112313101323/5000000000000:ℚ),(21264253/50000000:ℚ),(1538959/100000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(1454632434513/2500000000000:ℚ),(50768909/100000000:ℚ),(36101863/100000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(7986809445209/10000000000000:ℚ),(42276627/100000000:ℚ),(11555387/100000000:ℚ)⟩⟩]
  capPower := ![![⟨(1141028118743/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1141028118743/10000000000000:ℚ),(1141028118743/10000000000000:ℚ)⟩,⟨(1141028118743/10000000000000:ℚ),(1141028118743/10000000000000:ℚ)⟩,⟨(1141028118743/10000000000000:ℚ),(1141028118743/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1141028118743/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1141028118743/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1141028118743/10000000000000:ℚ),(1141028118743/10000000000000:ℚ)⟩,⟨(1141028118743/10000000000000:ℚ),(1141028118743/10000000000000:ℚ)⟩,⟨(1141028118743/10000000000000:ℚ),(1141028118743/10000000000000:ℚ)⟩],![⟨(1141028118743/10000000000000:ℚ),(1141028118743/10000000000000:ℚ)⟩,⟨(1141028118743/10000000000000:ℚ),(1141028118743/10000000000000:ℚ)⟩,⟨(1141028118743/10000000000000:ℚ),(1141028118743/10000000000000:ℚ)⟩,⟨(1141028118743/10000000000000:ℚ),(1141028118743/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1141028118743/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(20310126933/50000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1141028118743/10000000000000:ℚ),(1141028118743/10000000000000:ℚ)⟩,⟨(1141028118743/10000000000000:ℚ),(1141028118743/10000000000000:ℚ)⟩,⟨(1141028118743/10000000000000:ℚ),(1141028118743/10000000000000:ℚ)⟩,⟨(20310126933/50000000000:ℚ),(1141028118743/10000000000000:ℚ)⟩],![⟨(20310126933/50000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(20310126933/50000000000:ℚ),(1141028118743/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1141028118743/10000000000000:ℚ)⟩],![⟨(1141028118743/10000000000000:ℚ),(1141028118743/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1141028118743/10000000000000:ℚ)⟩,⟨(1141028118743/10000000000000:ℚ),(1141028118743/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1141028118743/10000000000000:ℚ),(1141028118743/10000000000000:ℚ)⟩,⟨(20310126933/50000000000:ℚ),(1141028118743/10000000000000:ℚ)⟩,⟨(1141028118743/10000000000000:ℚ),(1141028118743/10000000000000:ℚ)⟩,⟨(20310126933/50000000000:ℚ),(20310126933/50000000000:ℚ)⟩,⟨(20310126933/50000000000:ℚ),(20310126933/50000000000:ℚ)⟩,⟨(20310126933/50000000000:ℚ),(20310126933/50000000000:ℚ)⟩],![⟨(20310126933/50000000000:ℚ),(20310126933/50000000000:ℚ)⟩,⟨(20310126933/50000000000:ℚ),(20310126933/50000000000:ℚ)⟩,⟨(20310126933/50000000000:ℚ),(20310126933/50000000000:ℚ)⟩,⟨(20310126933/50000000000:ℚ),(20310126933/50000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(20310126933/50000000000:ℚ),(1141028118743/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1141028118743/10000000000000:ℚ)⟩,⟨(20310126933/50000000000:ℚ),(20310126933/50000000000:ℚ)⟩,⟨(20310126933/50000000000:ℚ),(20310126933/50000000000:ℚ)⟩,⟨(20310126933/50000000000:ℚ),(20310126933/50000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(20310126933/50000000000:ℚ)⟩],![⟨(20310126933/50000000000:ℚ),(20310126933/50000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(20310126933/50000000000:ℚ)⟩,⟨(20310126933/50000000000:ℚ),(20310126933/50000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1141028118743/10000000000000:ℚ),(1141028118743/10000000000000:ℚ)⟩,⟨(20310126933/50000000000:ℚ),(1141028118743/10000000000000:ℚ)⟩,⟨(1141028118743/10000000000000:ℚ),(1141028118743/10000000000000:ℚ)⟩,⟨(20310126933/50000000000:ℚ),(20310126933/50000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1141028118743/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1141028118743/10000000000000:ℚ),(1141028118743/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1141028118743/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(1141028118743/10000000000000:ℚ),(130194516777/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(130194516777/10000000000000:ℚ)⟩],![⟨(20310126933/50000000000:ℚ),(1141028118743/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1141028118743/10000000000000:ℚ)⟩,⟨(20310126933/50000000000:ℚ),(20310126933/50000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1141028118743/10000000000000:ℚ),(130194516777/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(130194516777/10000000000000:ℚ)⟩,⟨(1141028118743/10000000000000:ℚ),(1141028118743/10000000000000:ℚ)⟩,⟨(1141028118743/10000000000000:ℚ),(1141028118743/10000000000000:ℚ)⟩,⟨(1141028118743/10000000000000:ℚ),(1141028118743/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1141028118743/10000000000000:ℚ)⟩]]
  bank := ![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(3/100:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(3/100:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(3/100:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(1/4:ℚ),(-1:ℚ),(0:ℚ),(1/4:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)]

private def tree_packet0 : ClippedChartTree 190 15 4 :=
  .split 1 true
  (.split 0 true
  (.split 1 false
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 3322491999030757482162402179029082910237330688278854063557952181676767317816105721906442852163733009910136524315568164069906068218120936828859246986245126780477026345079977391957166409009037959108693342634615999761829915935130595964983699924123904 (-37149740013860493227504061/9707940625000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3237504821076487181110684574095758341305202123454120951072658457557364421855968829125296645794062329332434194226283747137924099714435862239070858647469121502301060747516886333696541192008284937126187273246752197916686566349725931828108479983321344 (-36199472774217043675598463/9707940625000000000000000:ℚ) true)))
  (.split 2 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3325447075489504000862560043954417515656681684699681967469986518664569790349655896518169271565881364238202094916832422528820023485320024640358825830365806814710251570047473866706971120816102981537061712777055675008316729350306465772241010969084163 (-74365560684321057303671667/19415881250000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3296698842904740455088364586395479985372001154327808028329777573226130596615678650385301144939464483206275450922903535976125119744525400577978286444852866989864724147102895811718661623207237635690586550704160430798759540183845209883298509244850305 (-36861337749174132675964869/9707940625000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1309366061365327567244123800551387622795985883593591150202650157105762639132888551491916544471728644274551862542517292992314060720133813997548827653039777280630233739391390660688553994421107131210757173543422685182648680705014054995038946594472196 (-129092977637678879931924093/33766750000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 2860882655004920122288271388544377244455160568261352798857247579766127465065541376537970963224427834970301283549754638902383261058606628708077123359204955504502212160696623420427759028157447874105952899365001366826967003937778678351651666788417792 (-74187152396935454393277963/19415881250000000000000000:ℚ) true))))
  (.split 2 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3325646725218519764259961847037848623155007664001208645714513014788994835723760610093694236899563200356683258009517970078741535339130298404199595536557905288392813076894273397158886319290198028381557087695295824522047305229869120291622333421793541 (-743700268552218040255975863/194158812500000000000000000:ℚ) true))
  (.split 0 false
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2947369016188539072750518289840322259470605297836911905916289233044513035683448437889102830341869095679344691986650095415335464276657525577477853362907414097706231831055397806666822202364982079744082836222541504743205412459158617163165542638108801 (-1177559139522373380068953197/310654100000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2572907338887088365317500475940749609778684368060057996379141861263584806549341367402892823027267040566178979341157373468435192964651785680186739392617912450955276302798994071847684546036884540283923879831000274732283350815606705120672990569619585 (-365529159035594282279783199/97079406250000000000000000:ℚ) true)))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 1726469795152770369386581339594215426526594246938263191570165679518987631948163766892778953316497518915702512103662379729399425427123809635267202697715884261492722018518350803738971370969346184420441277846797703387693257431559261210308318955077896 (-1186804646380909218999188037/310654100000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1480590122994473310554413978892703016463203513671611082671063011904835769555590115146489781995298273023719436639232717107738484840233771355882825018228698962192457715007585411410021856631613833075829229846899228345665497418121412813892363503374601 (-5924277383593394784968886837/1553270500000000000000000000:ℚ) true)))))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3283692698424888649574423585987030335456785857243930094586698551807383259189948554243973717937178759251318911203687603774893351285075252535921945257811902041447861235441045393376169271785179529625269853935077414295920599354496682640672794011713797 (-1174909201954971910028211081/310654100000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3238223638241738216479548471241621783689390717575284427941663263870937404579573518988510528511739287067203183626106269299769943158985539313911421474956768501113756029860889546776331322399504434233057719897605107054367895949747160632274659471511681 (-36207508984493958876563451/9707940625000000000000000:ℚ) true))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2993079609566362548289414455462762718826043526617905384234424797807271001654683243264309105685979154181221283672944273610665290506782601535230848485688668620577467642261236932128075624341974347654855305973204782714614419098524916129389352899235969 (-735529406828668102979554251/194158812500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2688222912565126134148566292796022787088310826064836098582816517710319581077399109302925904168020938437240603611018328803807320048241724085732211368319118522730132448651566125898010313269078757045233363518133331798293713916468071124220744447664257 (-2938811838208535816711910477/776635250000000000000000000:ℚ) true)))))))
  (.split 0 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2695547882701232810032772460929274602372155300233811512918622737536637386351432998897841050622129906066914595934071789089304241592312404500875774227655728510879209466050243280066480523975726807853991694540916679451136271150873093808494189980221696 (-739359404939424334817482203/194158812500000000000000000:ℚ) true))
  (.split 2 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3302294974017534986591603877595316043606202711862971034388255948815775823794042296997117896823184210354006932596552220903255761406178672041574884693277666875017611704433810601425233006194495610229795985760648261810470932155188256731910555921293568 (-1476956389160783205739051461/388317625000000000000000000:ℚ) true))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2651908332931171977169822194966473636682727306761605948598638812614408996507076465220167580075781835892271344083740216496355672310943965440856768685776740921286902129977991386140174080759737509746634988812750256288631524745207374395951405411668098 (-5948636856648290212994223807/1553270500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2338564217293340134243578959135742640284331314521186297988640868652292864428727168041645447771331119942212761608592014137835025120246467526924116212929121114086016025159529339627633331130014747712717743269666708290766799994132336070580220011397390 (-5918961592535917383578503023/1553270500000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3311279055541654377051197616104754313476416287208090365736713361721052092688625078869411738015633059322409885133994991785776715822598562107731032492790546751483672731498285807109476180910657501996539966265835430121744333780177932198427123543441664 (-18512181299561599378654239/4853970312500000000000000:ℚ) true))))
  (.split 2 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3299209845230416324387487002429819738093647112407125531722093191651069118642109395276654573627420740980209495140007839099933697403298979784820777184623749539320762145967327383152585233056772763321397067129124519897273787680024401736087434812420357 (-737788274098384972415696253/194158812500000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2964580359598645294260391558423725600349631071654243647919699386810637524493291329530022767312094302128952811522569736537457368185712118786518786694753089109276959037127866201828507504312205698198989892795854133801373843932650824894559539915084042 (-5920368522687144047404001013/1553270500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1844784464603584295530310236382686685300717770767173081905354933951180197635056445451748893319884775885181644314058237460136251456597327567068753010452875422244180995925845808799799107557532276651521445085491111036155316041694590667426698725630221 (-5937292818447305522887020141/1553270500000000000000000000:ℚ) true))))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3235528379923491697597022563742366991755962306743862094305155105768316202004179037386400018081927386749854759971919312199197072689667722436971747438403348657867687984711798414774052599288635853461292551731189968053062574849549076055938917697310981 (-5788379739141399430623305793/1553270500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3323850164173623531045130270163948538286110284444947016012544562260891549463400131606008868797640365474144706430176328496198709023714794824011235356503844528173672203522631372930426612422901237274128655058151365439664294666230388115830377880887557 (-5946387890071837788959815317/1553270500000000000000000000:ℚ) true)))))

private theorem cap_checked_packet0 : ∀ j,ClippedCapPowers.Valid (model_packet0.capPower j) (model_packet0.caps j) (100211/32000:ℚ) := by
  decide +kernel

private def supportIndex_packet0 {n : ℕ} (start : ℕ) (bound : start+n≤190) (j : Fin n) :
    Fin 190 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le bound⟩

private theorem supportThrough32_packet0 : ∀ j : Fin 32,((model_packet0.core.support (supportIndex_packet0 0 (by decide) j)).witness).Valid supportGrid310SharedP10041D3200N128 (10041/6841:ℚ) := by
  have packed : ∀ j : Fin 32,((model_packet0.core.support (supportIndex_packet0 0 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem supportThrough64_packet0 : ∀ j : Fin 32,((model_packet0.core.support (supportIndex_packet0 32 (by decide) j)).witness).Valid supportGrid310SharedP10041D3200N128 (10041/6841:ℚ) := by
  have packed : ∀ j : Fin 32,((model_packet0.core.support (supportIndex_packet0 32 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem supportThrough96_packet0 : ∀ j : Fin 32,((model_packet0.core.support (supportIndex_packet0 64 (by decide) j)).witness).Valid supportGrid310SharedP10041D3200N128 (10041/6841:ℚ) := by
  have packed : ∀ j : Fin 32,((model_packet0.core.support (supportIndex_packet0 64 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem supportThrough128_packet0 : ∀ j : Fin 32,((model_packet0.core.support (supportIndex_packet0 96 (by decide) j)).witness).Valid supportGrid310SharedP10041D3200N128 (10041/6841:ℚ) := by
  have packed : ∀ j : Fin 32,((model_packet0.core.support (supportIndex_packet0 96 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem supportThrough160_packet0 : ∀ j : Fin 32,((model_packet0.core.support (supportIndex_packet0 128 (by decide) j)).witness).Valid supportGrid310SharedP10041D3200N128 (10041/6841:ℚ) := by
  have packed : ∀ j : Fin 32,((model_packet0.core.support (supportIndex_packet0 128 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem supportThrough190 : ∀ j : Fin 30,((model_packet0.core.support (supportIndex_packet0 160 (by decide) j)).witness).Valid supportGrid310SharedP10041D3200N128 (10041/6841:ℚ) := by
  have packed : ∀ j : Fin 30,((model_packet0.core.support (supportIndex_packet0 160 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem support_checked_packet0 : ∀ j,((model_packet0.core.support j).witness).Valid supportGrid310SharedP10041D3200N128 (10041/6841:ℚ) := by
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
    have valid := supportThrough160_packet0 offset
    rwa [atIndex] at valid
  by_cases h190 : j.val<190
  · let offset : Fin 30 := ⟨j.val-160,by omega⟩
    have atIndex : supportIndex_packet0 160 (by decide) offset=j := by
      apply Fin.ext
      change 160+(j.val-160)=j.val
      omega
    have valid := supportThrough190 offset
    rwa [atIndex] at valid
  omega

private def packedTree0_packet0 : ClippedChartTree 190 15 4 :=
  .split 2 true
  (.leaf (decodeClippedLeaf 16 3322491999030757482162402179029082910237330688278854063557952181676767317816105721906442852163733009910136524315568164069906068218120936828859246986245126780477026345079977391957166409009037959108693342634615999761829915935130595964983699924123904 (-37149740013860493227504061/9707940625000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3237504821076487181110684574095758341305202123454120951072658457557364421855968829125296645794062329332434194226283747137924099714435862239070858647469121502301060747516886333696541192008284937126187273246752197916686566349725931828108479983321344 (-36199472774217043675598463/9707940625000000000000000:ℚ) true))

private theorem packedTree0OK_packet0 : packedTree0_packet0.checkList model_packet0 ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 1 false false)=true := by
  decide +kernel

private def packedTree1_packet0 : ClippedChartTree 190 15 4 :=
  .split 2 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3325447075489504000862560043954417515656681684699681967469986518664569790349655896518169271565881364238202094916832422528820023485320024640358825830365806814710251570047473866706971120816102981537061712777055675008316729350306465772241010969084163 (-74365560684321057303671667/19415881250000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3296698842904740455088364586395479985372001154327808028329777573226130596615678650385301144939464483206275450922903535976125119744525400577978286444852866989864724147102895811718661623207237635690586550704160430798759540183845209883298509244850305 (-36861337749174132675964869/9707940625000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1309366061365327567244123800551387622795985883593591150202650157105762639132888551491916544471728644274551862542517292992314060720133813997548827653039777280630233739391390660688553994421107131210757173543422685182648680705014054995038946594472196 (-129092977637678879931924093/33766750000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 2860882655004920122288271388544377244455160568261352798857247579766127465065541376537970963224427834970301283549754638902383261058606628708077123359204955504502212160696623420427759028157447874105952899365001366826967003937778678351651666788417792 (-74187152396935454393277963/19415881250000000000000000:ℚ) true))

private theorem packedTree1OK_packet0 : packedTree1_packet0.checkList model_packet0 ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 1 false true)=true := by
  decide +kernel

private def packedTree2_packet0 : ClippedChartTree 190 15 4 :=
  .split 1 false packedTree0_packet0 packedTree1_packet0

private theorem packedTree2OK_packet0 : packedTree2_packet0.checkList model_packet0 (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 1 true false).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree0OK_packet0,packedTree1OK_packet0⟩

private def packedTree3_packet0 : ClippedChartTree 190 15 4 :=
  .leaf (decodeClippedLeaf 16 3325646725218519764259961847037848623155007664001208645714513014788994835723760610093694236899563200356683258009517970078741535339130298404199595536557905288392813076894273397158886319290198028381557087695295824522047305229869120291622333421793541 (-743700268552218040255975863/194158812500000000000000000:ℚ) true)

private theorem packedTree3OK_packet0 : packedTree3_packet0.checkList model_packet0 (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 1 true false).bisect 0 true true).bisect 2 true false).bisect 1 false false)=true := by
  decide +kernel

private def packedTree4_packet0 : ClippedChartTree 190 15 4 :=
  .split 0 false
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2947369016188539072750518289840322259470605297836911905916289233044513035683448437889102830341869095679344691986650095415335464276657525577477853362907414097706231831055397806666822202364982079744082836222541504743205412459158617163165542638108801 (-1177559139522373380068953197/310654100000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2572907338887088365317500475940749609778684368060057996379141861263584806549341367402892823027267040566178979341157373468435192964651785680186739392617912450955276302798994071847684546036884540283923879831000274732283350815606705120672990569619585 (-365529159035594282279783199/97079406250000000000000000:ℚ) true)))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 1726469795152770369386581339594215426526594246938263191570165679518987631948163766892778953316497518915702512103662379729399425427123809635267202697715884261492722018518350803738971370969346184420441277846797703387693257431559261210308318955077896 (-1186804646380909218999188037/310654100000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1480590122994473310554413978892703016463203513671611082671063011904835769555590115146489781995298273023719436639232717107738484840233771355882825018228698962192457715007585411410021856631613833075829229846899228345665497418121412813892363503374601 (-5924277383593394784968886837/1553270500000000000000000000:ℚ) true)))

private theorem packedTree4OK_packet0 : packedTree4_packet0.checkList model_packet0 (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 1 true false).bisect 0 true true).bisect 2 true false).bisect 1 false true)=true := by
  decide +kernel

private def packedTree5_packet0 : ClippedChartTree 190 15 4 :=
  .split 1 false packedTree3_packet0 packedTree4_packet0

private theorem packedTree5OK_packet0 : packedTree5_packet0.checkList model_packet0 ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 1 true false).bisect 0 true true).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree3OK_packet0,packedTree4OK_packet0⟩

private def packedTree6_packet0 : ClippedChartTree 190 15 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 3283692698424888649574423585987030335456785857243930094586698551807383259189948554243973717937178759251318911203687603774893351285075252535921945257811902041447861235441045393376169271785179529625269853935077414295920599354496682640672794011713797 (-1174909201954971910028211081/310654100000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3238223638241738216479548471241621783689390717575284427941663263870937404579573518988510528511739287067203183626106269299769943158985539313911421474956768501113756029860889546776331322399504434233057719897605107054367895949747160632274659471511681 (-36207508984493958876563451/9707940625000000000000000:ℚ) true))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2993079609566362548289414455462762718826043526617905384234424797807271001654683243264309105685979154181221283672944273610665290506782601535230848485688668620577467642261236932128075624341974347654855305973204782714614419098524916129389352899235969 (-735529406828668102979554251/194158812500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2688222912565126134148566292796022787088310826064836098582816517710319581077399109302925904168020938437240603611018328803807320048241724085732211368319118522730132448651566125898010313269078757045233363518133331798293713916468071124220744447664257 (-2938811838208535816711910477/776635250000000000000000000:ℚ) true))))

private theorem packedTree6OK_packet0 : packedTree6_packet0.checkList model_packet0 ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 1 true false).bisect 0 true true).bisect 2 true true)=true := by
  decide +kernel

private def packedTree7_packet0 : ClippedChartTree 190 15 4 :=
  .split 2 true packedTree5_packet0 packedTree6_packet0

private theorem packedTree7OK_packet0 : packedTree7_packet0.checkList model_packet0 (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 1 true false).bisect 0 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree5OK_packet0,packedTree6OK_packet0⟩

private def packedTree8_packet0 : ClippedChartTree 190 15 4 :=
  .split 0 true packedTree2_packet0 packedTree7_packet0

private theorem packedTree8OK_packet0 : packedTree8_packet0.checkList model_packet0 ((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree2OK_packet0,packedTree7OK_packet0⟩

private def packedTree9_packet0 : ClippedChartTree 190 15 4 :=
  .leaf (decodeClippedLeaf 16 2695547882701232810032772460929274602372155300233811512918622737536637386351432998897841050622129906066914595934071789089304241592312404500875774227655728510879209466050243280066480523975726807853991694540916679451136271150873093808494189980221696 (-739359404939424334817482203/194158812500000000000000000:ℚ) true)

private theorem packedTree9OK_packet0 : packedTree9_packet0.checkList model_packet0 ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 1 true true).bisect 0 true false).bisect 1 false false)=true := by
  decide +kernel

private def packedTree10_packet0 : ClippedChartTree 190 15 4 :=
  .split 2 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3302294974017534986591603877595316043606202711862971034388255948815775823794042296997117896823184210354006932596552220903255761406178672041574884693277666875017611704433810601425233006194495610229795985760648261810470932155188256731910555921293568 (-1476956389160783205739051461/388317625000000000000000000:ℚ) true))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2651908332931171977169822194966473636682727306761605948598638812614408996507076465220167580075781835892271344083740216496355672310943965440856768685776740921286902129977991386140174080759737509746634988812750256288631524745207374395951405411668098 (-5948636856648290212994223807/1553270500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2338564217293340134243578959135742640284331314521186297988640868652292864428727168041645447771331119942212761608592014137835025120246467526924116212929121114086016025159529339627633331130014747712717743269666708290766799994132336070580220011397390 (-5918961592535917383578503023/1553270500000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3311279055541654377051197616104754313476416287208090365736713361721052092688625078869411738015633059322409885133994991785776715822598562107731032492790546751483672731498285807109476180910657501996539966265835430121744333780177932198427123543441664 (-18512181299561599378654239/4853970312500000000000000:ℚ) true))

private theorem packedTree10OK_packet0 : packedTree10_packet0.checkList model_packet0 ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 1 true true).bisect 0 true false).bisect 1 false true)=true := by
  decide +kernel

private def packedTree11_packet0 : ClippedChartTree 190 15 4 :=
  .split 1 false packedTree9_packet0 packedTree10_packet0

private theorem packedTree11OK_packet0 : packedTree11_packet0.checkList model_packet0 (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 1 true true).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree9OK_packet0,packedTree10OK_packet0⟩

private def packedTree12_packet0 : ClippedChartTree 190 15 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 3299209845230416324387487002429819738093647112407125531722093191651069118642109395276654573627420740980209495140007839099933697403298979784820777184623749539320762145967327383152585233056772763321397067129124519897273787680024401736087434812420357 (-737788274098384972415696253/194158812500000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2964580359598645294260391558423725600349631071654243647919699386810637524493291329530022767312094302128952811522569736537457368185712118786518786694753089109276959037127866201828507504312205698198989892795854133801373843932650824894559539915084042 (-5920368522687144047404001013/1553270500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1844784464603584295530310236382686685300717770767173081905354933951180197635056445451748893319884775885181644314058237460136251456597327567068753010452875422244180995925845808799799107557532276651521445085491111036155316041694590667426698725630221 (-5937292818447305522887020141/1553270500000000000000000000:ℚ) true)))

private theorem packedTree12OK_packet0 : packedTree12_packet0.checkList model_packet0 ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 1 true true).bisect 0 true true).bisect 2 true false)=true := by
  decide +kernel

private def packedTree13_packet0 : ClippedChartTree 190 15 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 3235528379923491697597022563742366991755962306743862094305155105768316202004179037386400018081927386749854759971919312199197072689667722436971747438403348657867687984711798414774052599288635853461292551731189968053062574849549076055938917697310981 (-5788379739141399430623305793/1553270500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3323850164173623531045130270163948538286110284444947016012544562260891549463400131606008868797640365474144706430176328496198709023714794824011235356503844528173672203522631372930426612422901237274128655058151365439664294666230388115830377880887557 (-5946387890071837788959815317/1553270500000000000000000000:ℚ) true))

private theorem packedTree13OK_packet0 : packedTree13_packet0.checkList model_packet0 ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 1 true true).bisect 0 true true).bisect 2 true true)=true := by
  decide +kernel

private def packedTree14_packet0 : ClippedChartTree 190 15 4 :=
  .split 2 true packedTree12_packet0 packedTree13_packet0

private theorem packedTree14OK_packet0 : packedTree14_packet0.checkList model_packet0 (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 1 true true).bisect 0 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree12OK_packet0,packedTree13OK_packet0⟩

private def packedTree15_packet0 : ClippedChartTree 190 15 4 :=
  .split 0 true packedTree11_packet0 packedTree14_packet0

private theorem packedTree15OK_packet0 : packedTree15_packet0.checkList model_packet0 ((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 1 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree11OK_packet0,packedTree14OK_packet0⟩

private def packedTree16_packet0 : ClippedChartTree 190 15 4 :=
  .split 1 true packedTree8_packet0 packedTree15_packet0

private theorem packedTree16OK_packet0 : packedTree16_packet0.checkList model_packet0 (((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree8OK_packet0,packedTree15OK_packet0⟩

private theorem tree_checked_packet0 : tree_packet0.check model_packet0 (((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false)=true := by
  rw [show tree_packet0=packedTree16_packet0 from rfl]
  apply ClippedChartTree.check_of_checkList
  exact packedTree16OK_packet0

private theorem numeric310Signed330TailsG0S6CompactSplitPartTbiGrouped4Support16 (p : ℝ) (hL : (100211/32000 : ℝ)≤p) (hU : p≤(10041/3200 : ℝ)) (X : Matrix3)
    (chart : ChartFacts model_packet0.core.parameters p X model_packet0.core.orders model_packet0.core.signs)
    (mainPos : ∀ i,0<signedPair X model_packet0.core.signs i (model_packet0.core.orders i 0))
    (bank : ∀ j,(model_packet0.bank j).eval (chartPoint p X)≤(model_packet0.bank j).bound)
    (ranges : (((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).Contains X model_packet0.core.orders model_packet0.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(100211/32000 : ℝ) by norm_num).trans_le hL
  have hCore : ChartReplayFacts model_packet0.core p (100211/32000:ℚ) (10041/3200:ℚ) (10041/6841:ℚ) supportGrid310SharedP10041D3200N128 X := by
    refine ⟨chart,pPositive,by norm_num,by norm_num,(by simpa using hL),(by simpa using hU),by norm_num,by norm_num,
      by norm_num,by decide,supportGridValid310SharedP10041D3200N128,support_checked_packet0,(fun j => Fin.elim0 j),mainPos,?_⟩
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

private def supportWords_packet1 : Array ℕ := #[537170871044333544005866867770675987462775229386993669929077946075520123342096130936027468380537512941440190105694727950735074829167263078491192398757869521364308384156644405568912015156684890865700886487305528953699539984618583616470831173965290144201636268764709962154803546491465325770256289473232702352368101484014229194533958009878149049798271116702254242119576286309016413866181238838977868271743698559010409,
  845864791191835235457762414968860173032754299581319083367005691724680864054633393904130771581886324982932850995184438158855166635200921149667980048238641425849319430486279416353319583309906905064411376638549507280546745924468903101755824698279693252736571711488719927937436336637407467029468834078587951421470082280612054913393298192487028272922664072588223361269873641848079556847209824979978459855212856452027523,
  605194758850318973732316912345983734097577730135237211171156521621094863957711152704211952411917753951329400013485236312729255095220793714995375270589794932055090227535288560027478189833123284741484521428819523129058707330310863128204689611320442476160584655069160372424850704107390129837865551771957735167064570341359424697121807069025132379481934667512184322097224927275257237470136788346331687459532292193842647,
  1102589307552438184174810287136768768297656861440765193981175687745208708991209060239710937128332165267497720410024402204440834049409758331689458797487695392166968874268466421863484520013972780835099283206709052821917677277251677191595373783163006218589409230131519344508103301781310705768413468184087030375380218443639310025026687608287922164965460922765751600918108574648175066769855528998428820393781755629645647,
  794505204015161919984877257450575810309813459115629480233530911576776325634560352804305374915394151404723237596626988609209213378670841150056113788672718290633697638265580604356590547585831583491338628043222546134328069904046195868988120102301145814488319321409726181066934160763112451961681660942249273374303817303427941174027668206094448091212834623596798505949679468412821704247229822744721624279730341655988938,
  607428591806790036331858485407002594612725237774354764494854144765346417935015182544020785888797463830726839060244646137411748895655037564472207058820881304507213076335713837317864233631121695312617742818474456718371141499495472426529987813676975248115824040355515763083761913783969948721741638445996748836095942136150644422488434716268777931710442382587095479186699362210802905808746992620017825276713120660104025,
  778577767893328379192270949699752310356231807618571429187894897849514307452932650730411604966257931988715900133192476338577163659875545401645279311863383244877427016346209705355831219616565091956125027651581873721813431587294089318419060764974352674994664160980037830357344159208856727519321404590243257515682285672329330682712378939729748050979299955363646176606097869487248726857269742430812623802213670675381635,
  856377020602414764236600821299213109057036519292384659513888633439953741314552510857681569028470844367829913904105036261409706362227337143576439635498951035344348753708915724582903505244635102999930155147550342749301144187236043673399743771393410687363112476300459721128786003095282619235628647268524495181769343969052859306920544837955945182170730566436290012188516505924849808142283470445014431492762607400914404,
  873083965005576227696082268551711223204065219332398622773023128571819096333153313963514956267023365376825215200906626978261846704768158966771787216957670005941572534436741606409273466491161773094521632107989059084984557219378293034782736508137958010352931116764839932631579075321236292953294515524236315448194469257515332010164792082036319697704030481833180641760920687099011247881804046265322330466288445968449027,
  790004421754072693284400065138997451394553435785118966310240343287080786437932631758829116945020407093467942349551084965309092354167891979426889819561353666742779898550707800822575268623720936155260096692740046143894559742152364759264336902525718873955616635272668029096856656761495560353549729791887451828137738362344057559384991528552361363026569728882660083699263642776037518133091249364177698491530346396530884,
  1097056158339546966673533791969342093988034011935744214256839373817308765451439948428239842611327922617025988028374100731479013997442877797639846045237788408611103933889414040141020233610712973271285638205426497078092853953758004586378102847935927064862111415044593997961653209573762138224306682971989296274234532168675341560723952131460006936753460052887670036596258733940650624356002389199447215448053920073406116,
  628964347210052432913300843837243253293620049045301950468073553234294078626623327918107951372568151329780381131950279439361222389376816725629421873079683761963864468396743354120793538168404802645249027624736140391550388697346104893596229628028046891285474871577601601214604130183748605705691099254053713447370850970490076790799818057463945528529180788722223351652134488767940055663443656808278950145529395158771044,
  153258473588672661506929945336569677940429241879976783577628185368474151661913537379087557804958323748949237572390239544326820165735942383429397460577833265479303301976842327324761363977293648375157398134505310530272148373281280054906042731809951285682821154488116440361952156562072101]

private def model_packet1 : ClippedChartReplay 128 203 16 4 where
  core := ⟨⟨(353657822029/310654100000:ℚ),(3696547985829/1553270500000:ℚ),(877/1250:ℚ),(1238738401323/5000000000000:ℚ),(1724778898959/10000000000000:ℚ)⟩,![![0,1,2],![1,0,2],![2,0,1]],![![true,true,true],![true,true,false],![true,true,true]],
    (fun j => decodeChartSupport supportGrid310SharedP10041D3200N128 (by decide) (10041/6841:ℚ) supportWords_packet1[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(7666886435671/10000000000000:ℚ),(30115237/100000000:ℚ),(30115237/100000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(702103/10000000:ℚ),(702103/10000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(4112313101323/5000000000000:ℚ),(21264253/50000000:ℚ),(1538959/100000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(3/4:ℚ),(1:ℚ)⟩,⟨(1575975273243/2500000000000:ℚ),(6598609/25000000:ℚ),(50768909/100000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(1787636159513/2500000000000:ℚ),(30115237/100000000:ℚ),(40442073/100000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(8513932102629/10000000000000:ℚ),(15867087/50000000:ℚ),(11555387/100000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(6973037681193/10000000000000:ℚ),(52819079/100000000:ℚ),(9936449/100000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(1575975273243/2500000000000:ℚ),(50768909/100000000:ℚ),(6598609/25000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(3/4:ℚ),(1:ℚ)⟩,⟨(5219758622757/10000000000000:ℚ),(45809289/100000000:ℚ),(45809289/100000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(8753118448317/10000000000000:ℚ),(31958661/100000000:ℚ),(1538959/100000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(3583820851323/5000000000000:ℚ),(53098351/100000000:ℚ),(164309/12500000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(7986809445209/10000000000000:ℚ),(42276627/100000000:ℚ),(11555387/100000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(4112313101323/5000000000000:ℚ),(21264253/50000000:ℚ),(6547173/100000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(4112313101323/5000000000000:ℚ),(6547173/100000000:ℚ),(21264253/50000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(1454632434513/2500000000000:ℚ),(50768909/100000000:ℚ),(36101863/100000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(1658550709513/2500000000000:ℚ),(40442073/100000000:ℚ),(40442073/100000000:ℚ)⟩⟩]
  capPower := ![![⟨(1141028118743/10000000000000:ℚ),(1141028118743/10000000000000:ℚ)⟩,⟨(20310126933/50000000000:ℚ),(1141028118743/10000000000000:ℚ)⟩,⟨(1141028118743/10000000000000:ℚ),(1141028118743/10000000000000:ℚ)⟩,⟨(20310126933/50000000000:ℚ),(20310126933/50000000000:ℚ)⟩,⟨(20310126933/50000000000:ℚ),(20310126933/50000000000:ℚ)⟩,⟨(20310126933/50000000000:ℚ),(20310126933/50000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1141028118743/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1141028118743/10000000000000:ℚ),(1141028118743/10000000000000:ℚ)⟩,⟨(1141028118743/10000000000000:ℚ),(1141028118743/10000000000000:ℚ)⟩,⟨(1141028118743/10000000000000:ℚ),(1141028118743/10000000000000:ℚ)⟩],![⟨(1141028118743/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(1141028118743/10000000000000:ℚ),(130194516777/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(130194516777/10000000000000:ℚ)⟩],![⟨(20310126933/50000000000:ℚ),(20310126933/50000000000:ℚ)⟩,⟨(20310126933/50000000000:ℚ),(20310126933/50000000000:ℚ)⟩,⟨(20310126933/50000000000:ℚ),(20310126933/50000000000:ℚ)⟩,⟨(20310126933/50000000000:ℚ),(20310126933/50000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1141028118743/10000000000000:ℚ),(1141028118743/10000000000000:ℚ)⟩,⟨(20310126933/50000000000:ℚ),(1141028118743/10000000000000:ℚ)⟩,⟨(1141028118743/10000000000000:ℚ),(1141028118743/10000000000000:ℚ)⟩,⟨(20310126933/50000000000:ℚ),(20310126933/50000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1141028118743/10000000000000:ℚ),(130194516777/10000000000000:ℚ)⟩,⟨(20310126933/50000000000:ℚ),(130194516777/10000000000000:ℚ)⟩,⟨(1141028118743/10000000000000:ℚ),(1141028118743/10000000000000:ℚ)⟩,⟨(1141028118743/10000000000000:ℚ),(1141028118743/10000000000000:ℚ)⟩,⟨(1141028118743/10000000000000:ℚ),(1141028118743/10000000000000:ℚ)⟩,⟨(20310126933/50000000000:ℚ),(1141028118743/10000000000000:ℚ)⟩],![⟨(20310126933/50000000000:ℚ),(130194516777/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(130194516777/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(20310126933/50000000000:ℚ),(1141028118743/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1141028118743/10000000000000:ℚ)⟩],![⟨(20310126933/50000000000:ℚ),(1141028118743/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1141028118743/10000000000000:ℚ)⟩,⟨(20310126933/50000000000:ℚ),(20310126933/50000000000:ℚ)⟩,⟨(20310126933/50000000000:ℚ),(20310126933/50000000000:ℚ)⟩,⟨(20310126933/50000000000:ℚ),(20310126933/50000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(20310126933/50000000000:ℚ)⟩],![⟨(20310126933/50000000000:ℚ),(20310126933/50000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(20310126933/50000000000:ℚ)⟩,⟨(20310126933/50000000000:ℚ),(20310126933/50000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1141028118743/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(20310126933/50000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(1141028118743/10000000000000:ℚ),(130194516777/10000000000000:ℚ)⟩,⟨(20310126933/50000000000:ℚ),(130194516777/10000000000000:ℚ)⟩],![⟨(20310126933/50000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(20310126933/50000000000:ℚ),(130194516777/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(130194516777/10000000000000:ℚ)⟩],![⟨(1141028118743/10000000000000:ℚ),(130194516777/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(130194516777/10000000000000:ℚ)⟩,⟨(1141028118743/10000000000000:ℚ),(1141028118743/10000000000000:ℚ)⟩,⟨(1141028118743/10000000000000:ℚ),(1141028118743/10000000000000:ℚ)⟩,⟨(1141028118743/10000000000000:ℚ),(1141028118743/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1141028118743/10000000000000:ℚ)⟩],![⟨(1141028118743/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1141028118743/10000000000000:ℚ),(1141028118743/10000000000000:ℚ)⟩,⟨(1141028118743/10000000000000:ℚ),(1141028118743/10000000000000:ℚ)⟩,⟨(1141028118743/10000000000000:ℚ),(1141028118743/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1141028118743/10000000000000:ℚ)⟩],![⟨(1141028118743/10000000000000:ℚ),(1141028118743/10000000000000:ℚ)⟩,⟨(1141028118743/10000000000000:ℚ),(1141028118743/10000000000000:ℚ)⟩,⟨(1141028118743/10000000000000:ℚ),(1141028118743/10000000000000:ℚ)⟩,⟨(1141028118743/10000000000000:ℚ),(1141028118743/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(20310126933/50000000000:ℚ),(1141028118743/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1141028118743/10000000000000:ℚ)⟩,⟨(20310126933/50000000000:ℚ),(20310126933/50000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1141028118743/10000000000000:ℚ),(1141028118743/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1141028118743/10000000000000:ℚ)⟩,⟨(1141028118743/10000000000000:ℚ),(1141028118743/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩]]
  bank := ![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(3/100:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(3/100:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(3/100:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(1/4:ℚ),(-1:ℚ),(0:ℚ),(1/4:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)]

private def tree_packet1 : ClippedChartTree 203 16 4 :=
  .split 1 true
  (.split 1 false
  (.split 0 false
  (.split 2 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3282104304455569087642743751543289134688700231093130195136914842112938716636230038079894440777332465157887981420177094883348395437105147446621998363170855144222652421492955238625656962924497431337341317353155687830955290013843628687490916663234816 (-740147156944592150950456353/194158812500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2003587552113226474389913673242626862991518094512983809017866352108321285852363791396238418376781371039209775803386218701103795303803603592433851362980767854001102810816961727086295815051610557902021948050716281197477795984644976060363258656862337 (-5877696485092930930604348151/1553270500000000000000000000:ℚ) true)))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3311876962851445880809767208066914132584708389559344732236446161617702862610470580433680052507737548598404042158094060226133776841598328270391392443299955470956360393905059590901660820866094322069898449194927987937041042338592346509299971462496385 (-14812419377902334352464451/3883176250000000000000000:ℚ) true))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2411829494719372699858342826814860642839889286161710316583129557110474843534235599067015950436381037118660594443975726749992751237241978187633646559310795537373241037166746464044702792032906882181169403059911022219282041461378044818128168939405568 (-47644506860403359841342489/12526375000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1795876896915303020730175833483354982971149195586276302228078722218160526731729879572871305141354152711869549058207782293034814671972818101125738761027832932926636491617201564892206169974221683798699727752583528963589997683710802661319040823070849 (-5861419701786321482089060041/1553270500000000000000000000:ℚ) true)))))
  (.split 2 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 1969402699823430594274961230974418792111006919767906425363873297340922767672818300294728043565533933038630807332732696370150233852309793851067993903407378373896531929642561372124017711663075211308754999016599162722146301234346427392707168201470215 (-5913798055499948917691225757/1553270500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1545408536856066874548218118477930660187188614989881705919440033330817764708323106326930794844819535441610944331127624978611852011776869255830223468839483413837735243521608221821162913223106987333128148710150036569204451022863673867091611090575624 (-2956485327789621269093119713/776635250000000000000000000:ℚ) true)))
  (.split 0 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3288430947805802831592945274243979186788594945839409746998615161014305678542659659269422079042393855418709034708797598570239201813392702662667384725382488956603404378475618595038634253463701529933295364644538893687954178319024307203356187371139335 (-1470755689731775726251496311/388317625000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1595134160518150552731149639022930223157043170951966756896441613111270854542074890659472183570407732479741307452455857611108438236115863285580091666950557609301859228577211035578916324634887132219920306634947260588725455233126015203788822464893191 (-591274172707658855723095947/155327050000000000000000000:ℚ) true)))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2529096999387978948041601143838622597688320247046826755329668042202133033822663781426667987529539195895891279900165354788362889802176832767931509587531962807637056716932649705071317789696656291959354806096231580545295044061837949139341569356239112 (-739526730468063510781773729/194158812500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1040831836218252341746782110159896054852714384224901542646639573505364011414757914976914274716962455079267144126730415935500635342764705222017870590169636009295537038133422745909521251135610669850490301736393582637720403826344943808594674848583944 (-738810203931956172755951367/194158812500000000000000000:ℚ) true))))))
  (.split 0 false
  (.split 2 true
  (.split 0 true
  (.split 1 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2254783533200519071740092019429605573716856024393661966095227709540446297315755012300951353941054869032198196725362006939493518632067747231523429525459503549578864152245694672801715152858187875884241896052514611795303411492256773893932759214731520 (-1480876909186532158525272423/388317625000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1387778186384807131587037772940168720551406602630555573843451656382688032417511802195384063445140176760939878334346667978958390532116156272522660285344735757706873717188754564120091349252585393176571499828326665018825557274357072491217739837247744 (-5923878406104917279304739611/1553270500000000000000000000:ℚ) true)))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2165970477777658667687856426935311386817377319202610128303770279099009144009109728037323407337261837965127051035123412326499658758116227169349525733672114516735855096983853120196273255533273827574943837587134631732032475403746292563051656171516160 (-1475755230965991320406961089/388317625000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1454543634413869966258198438980426027666735590990203165457108225070144059191478330571628619894947758279528223817212704931798678291974826597305647867930342010229969350795873372751419056176992200824732191838169103095607126339399819622467117597466880 (-2956848760754941325302786791/776635250000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 1023077049631866290143588313973936312757513417612526142143383088729576528496239598061439019372489654945686071678617847782895100139354909245341425265435563810612974377021619732365196011027665414170678653852848155644140839939841101727385141772554370 (-2950576116439336082055968691/776635250000000000000000000:ℚ) true)))
  (.split 0 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2071711894599234082779670333941381317542533916845814156867182819180587799449269257653476795620365788552023767288091794297337913622832514520918994667223688210891214817713088854133713123960408474820896101906351009192565640661355829689915920024195328 (-5931603076097087676110300673/1553270500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1407711512264754036210438292807591714182726305451173905521989309890322585984293856127902116039600400819137109694331224046805685910885824296031375120540515875987400330721163915952495066567234753368073067361836113180924751116685329939099637703753984 (-1482035674695861976945800393/388317625000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 961276381145915762716737360599162017356423189543298596550956006993037103115887299717759559855835847576595048234386343068512545037700890436481388065892799381994138968608524212898861493006792366492724104458366674319318030923618534740890649994641537 (-2963266471174656319675406859/776635250000000000000000000:ℚ) true))))
  (.split 2 true
  (.split 0 true
  (.split 1 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1758924401884959502778615839042093364080999636150778447880754023681183059402346555113035592362896499656105394242625228854056209335253004976863003676957261514845145258062125997987797161307859934056437602677857014927751439901357878838181642453135623 (-1478877352966535212532531073/388317625000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 898977669285078405192103573797078849086912682834749842882202513296781854073939539085995280164426567193173322724514434900282179896353040405822046169844853780780453729026421744329029685447176595480567602641820020465720815094702610855260999832088839 (-1475208391254268289013090639/388317625000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1322352384130399952575905850735040204235880025568521175254874372052340050030887710434405980229107889335033439229106129080986253985779898447404305278863603892854858696657221555526503166490586083153853023341937147465667344284781825705418245639295239 (-5909652217698466589435777337/1553270500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 837982554245868800504085067589552156560864911297611571776076755549349378948746436876668227253793658779612572974247182240700421255395832019695123120894538291582973531166820626893176787789815488567495952809176299694055280295402014135964848187711752 (-2956610757336351821741546781/776635250000000000000000000:ℚ) true)))
  (.split 0 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 1534504900677082457096669612476464351582062002265935788994019704150055825052274336099762574016788070882628170780252531254553252612897323515360695935861846446969165201377672411287692652293437946391521684137528756583970145967641377909349654262870279 (-191862588300009544876131981/50105500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1064980805847936556821387135388829145651211478143982070827654783750838911465669642930029369997405350352059663591877489438320095118725070177863622037246912037196743507296414288526204838167893571054276508748571394790623030716395034296129759088242951 (-1480406640110096114025847671/388317625000000000000000000:ℚ) true)))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 877778410446276742243165126399747223245614476247766685387709661578667718932420410572916839893814186919554537769665450492453772715324096928948419090639451967461412854688546214329153681705904450022321054464576583466272686072686296216581684676768008 (-47471465590007244886085541/12426164000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 541047197921580046140507885117352071930843621814568439362946022142279274260017772303482285257403578223919534989025888857471002660167730259967011701105596491689622566984035950728075834612302818551815423904391462515371100725792366167511342441992456 (-367499451528253643170072917/97079406250000000000000000:ℚ) true)))))))
  (.split 1 false
  (.split 0 false
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 2839117578675784332902464365080670031273858378178845854806921428710878437569364207496629228713497078046848603748352251214395642312997833187307668313860984328470827374835115275769106323396846404344345045695850798484674990995451892822242498852577540 (-59282669696315936103537/15532705000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3293786405272660942334646278855802633956634125572605597114035410497469762950330097891008828926069291022564937384667994200025147515051507933419541898816695003236961712065106404195174756074605682084338955428178454987612230246440035962969184560033921 (-36828772909210141270027473/9707940625000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2923086217425432697840850137963520333962802451311280378385789351151664082658850989353008922030779809160846190484757466175055839706649136932475528549967445463639289585588159911133801620448372724415745036887492009894080999438992576393758776144605444 (-118743952424813153481753561/31065410000000000000000000:ℚ) true))))
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 2552422781798379225818053014005635912262630197568677349975992808776106788934853178807683275429987503035917555806852156936019606179439611256497512583530388856495620725583300187517646328600327508971713948302807906237971710512040654076511140910235918 (-2936613455868575910911075253/776635250000000000000000000:ℚ) true))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2439467372666404145417818989940007242912572298231234778357184211799176559996903888021531889794590768544306119095806033056711204969286329119958055187581627212324305278864314449528885085744387955229063939612317588943901824947413868704883096740761863 (-738181781051104837187971461/194158812500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2335220312242976517612028745851343715385006888117102973802639560535705737416410125277822160310498531899482413695296782577617133930533529359469273717572670447412784257579691371340715848684370974470686525059989405184839685899774650698418411330228488 (-5924704901602009511441571363/1553270500000000000000000000:ℚ) true)))))
  (.split 2 true
  (.split 0 false
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2069981831370146715305715785123603563439964948039345389989606708413755896603763527673084919798684076807962968139337048221493843235735206344514524008625117739184109804398647084532508124544911374632152459375408382676656642950188720133795960774226176 (-5934553838344095904874938257/1553270500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1375865648365810648923345773970227249058224919099470533290117931851991978875425515883432942017452355010865500698426048488061326767342305829055601122054857240356386299428479735740463376929588395236679631611260468505151682636114593478661395187261570 (-1455299141933361543515207781/388317625000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1464410472489336012588693813293732014568321344417782065515299736967153484195816194020879563458305957545479687897492308594703302489828129918661282332077676254185894513567735835012995379910801705591768602357502623735885234077573307793847924377534734 (-184347955884518066908878669/48539703125000000000000000:ℚ) true)))
  (.split 0 false
  (.split 0 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2393818927266850013807159246349437895516288802491306432354155011455315454546280760617488740643206621293535310641452846743836610018707775825528033603945542850794624232237787175722081944277737503135494600669241683894182320808850192563566662568747264 (-1476319977439371343120373403/388317625000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1838090585567845795565034117227633353929171516902062059915203969253772947840339292847925150557824505115370467271639601482346038491682436602046207691268471916822491810865537503798034974240053731590420652727430312971671486314883803048044134767530240 (-5918470807270684371513908241/1553270500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1465055993589687743853203205265108088378664019797283986847660201503782618751550141634773902377137514527138358236317906237459922429868754247922126617436328688205313149845140356877223897578349241004577196921656118562685997825356787200025815496638593 (-1479068711578985722072352349/388317625000000000000000000:ℚ) true)))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 1391103598113892277950824519654012845318816016389275975148012692417618795978352426816929550490364680759647497965635393106239172070413607690315217354895227159605219092189248310721557919406612482961065815392437813320947694366601092046317063188713735 (-1486840469579956868023985553/388317625000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1092959924642957731428508584993361111851481803439991202120984193888043139900882666257689050176299618806757725432612186502649974191992375316220190601540149910377736918689072107659640429824777690185641058460675214591296117246030017799594879351505160 (-59418317019424931733657/15532705000000000000000:ℚ) true))))))

private theorem cap_checked_packet1 : ∀ j,ClippedCapPowers.Valid (model_packet1.capPower j) (model_packet1.caps j) (100211/32000:ℚ) := by
  decide +kernel

private def supportIndex_packet1 {n : ℕ} (start : ℕ) (bound : start+n≤203) (j : Fin n) :
    Fin 203 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le bound⟩

private theorem supportThrough32_packet1 : ∀ j : Fin 32,((model_packet1.core.support (supportIndex_packet1 0 (by decide) j)).witness).Valid supportGrid310SharedP10041D3200N128 (10041/6841:ℚ) := by
  have packed : ∀ j : Fin 32,((model_packet1.core.support (supportIndex_packet1 0 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem supportThrough64_packet1 : ∀ j : Fin 32,((model_packet1.core.support (supportIndex_packet1 32 (by decide) j)).witness).Valid supportGrid310SharedP10041D3200N128 (10041/6841:ℚ) := by
  have packed : ∀ j : Fin 32,((model_packet1.core.support (supportIndex_packet1 32 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem supportThrough96_packet1 : ∀ j : Fin 32,((model_packet1.core.support (supportIndex_packet1 64 (by decide) j)).witness).Valid supportGrid310SharedP10041D3200N128 (10041/6841:ℚ) := by
  have packed : ∀ j : Fin 32,((model_packet1.core.support (supportIndex_packet1 64 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem supportThrough128_packet1 : ∀ j : Fin 32,((model_packet1.core.support (supportIndex_packet1 96 (by decide) j)).witness).Valid supportGrid310SharedP10041D3200N128 (10041/6841:ℚ) := by
  have packed : ∀ j : Fin 32,((model_packet1.core.support (supportIndex_packet1 96 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem supportThrough160_packet1 : ∀ j : Fin 32,((model_packet1.core.support (supportIndex_packet1 128 (by decide) j)).witness).Valid supportGrid310SharedP10041D3200N128 (10041/6841:ℚ) := by
  have packed : ∀ j : Fin 32,((model_packet1.core.support (supportIndex_packet1 128 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem supportThrough192 : ∀ j : Fin 32,((model_packet1.core.support (supportIndex_packet1 160 (by decide) j)).witness).Valid supportGrid310SharedP10041D3200N128 (10041/6841:ℚ) := by
  have packed : ∀ j : Fin 32,((model_packet1.core.support (supportIndex_packet1 160 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem supportThrough203 : ∀ j : Fin 11,((model_packet1.core.support (supportIndex_packet1 192 (by decide) j)).witness).Valid supportGrid310SharedP10041D3200N128 (10041/6841:ℚ) := by
  have packed : ∀ j : Fin 11,((model_packet1.core.support (supportIndex_packet1 192 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem support_checked_packet1 : ∀ j,((model_packet1.core.support j).witness).Valid supportGrid310SharedP10041D3200N128 (10041/6841:ℚ) := by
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
  by_cases h160 : j.val<160
  · let offset : Fin 32 := ⟨j.val-128,by omega⟩
    have atIndex : supportIndex_packet1 128 (by decide) offset=j := by
      apply Fin.ext
      change 128+(j.val-128)=j.val
      omega
    have valid := supportThrough160_packet1 offset
    rwa [atIndex] at valid
  by_cases h192 : j.val<192
  · let offset : Fin 32 := ⟨j.val-160,by omega⟩
    have atIndex : supportIndex_packet1 160 (by decide) offset=j := by
      apply Fin.ext
      change 160+(j.val-160)=j.val
      omega
    have valid := supportThrough192 offset
    rwa [atIndex] at valid
  by_cases h203 : j.val<203
  · let offset : Fin 11 := ⟨j.val-192,by omega⟩
    have atIndex : supportIndex_packet1 192 (by decide) offset=j := by
      apply Fin.ext
      change 192+(j.val-192)=j.val
      omega
    have valid := supportThrough203 offset
    rwa [atIndex] at valid
  omega

private def packedTree0_packet1 : ClippedChartTree 203 16 4 :=
  .split 0 true
  (.leaf (decodeClippedLeaf 16 3282104304455569087642743751543289134688700231093130195136914842112938716636230038079894440777332465157887981420177094883348395437105147446621998363170855144222652421492955238625656962924497431337341317353155687830955290013843628687490916663234816 (-740147156944592150950456353/194158812500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2003587552113226474389913673242626862991518094512983809017866352108321285852363791396238418376781371039209775803386218701103795303803603592433851362980767854001102810816961727086295815051610557902021948050716281197477795984644976060363258656862337 (-5877696485092930930604348151/1553270500000000000000000000:ℚ) true))

private theorem packedTree0OK_packet1 : packedTree0_packet1.checkList model_packet1 (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true false).bisect 1 false false).bisect 0 false false).bisect 2 true false)=true := by
  decide +kernel

private def packedTree1_packet1 : ClippedChartTree 203 16 4 :=
  .split 2 false
  (.leaf (decodeClippedLeaf 16 3311876962851445880809767208066914132584708389559344732236446161617702862610470580433680052507737548598404042158094060226133776841598328270391392443299955470956360393905059590901660820866094322069898449194927987937041042338592346509299971462496385 (-14812419377902334352464451/3883176250000000000000000:ℚ) true))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2411829494719372699858342826814860642839889286161710316583129557110474843534235599067015950436381037118660594443975726749992751237241978187633646559310795537373241037166746464044702792032906882181169403059911022219282041461378044818128168939405568 (-47644506860403359841342489/12526375000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1795876896915303020730175833483354982971149195586276302228078722218160526731729879572871305141354152711869549058207782293034814671972818101125738761027832932926636491617201564892206169974221683798699727752583528963589997683710802661319040823070849 (-5861419701786321482089060041/1553270500000000000000000000:ℚ) true)))

private theorem packedTree1OK_packet1 : packedTree1_packet1.checkList model_packet1 (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true false).bisect 1 false false).bisect 0 false false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree2_packet1 : ClippedChartTree 203 16 4 :=
  .split 2 true packedTree0_packet1 packedTree1_packet1

private theorem packedTree2OK_packet1 : packedTree2_packet1.checkList model_packet1 ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true false).bisect 1 false false).bisect 0 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree0OK_packet1,packedTree1OK_packet1⟩

private def packedTree3_packet1 : ClippedChartTree 203 16 4 :=
  .split 0 true
  (.leaf (decodeClippedLeaf 16 1969402699823430594274961230974418792111006919767906425363873297340922767672818300294728043565533933038630807332732696370150233852309793851067993903407378373896531929642561372124017711663075211308754999016599162722146301234346427392707168201470215 (-5913798055499948917691225757/1553270500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1545408536856066874548218118477930660187188614989881705919440033330817764708323106326930794844819535441610944331127624978611852011776869255830223468839483413837735243521608221821162913223106987333128148710150036569204451022863673867091611090575624 (-2956485327789621269093119713/776635250000000000000000000:ℚ) true))

private theorem packedTree3OK_packet1 : packedTree3_packet1.checkList model_packet1 (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true false).bisect 1 false false).bisect 0 false true).bisect 2 true false)=true := by
  decide +kernel

private def packedTree4_packet1 : ClippedChartTree 203 16 4 :=
  .split 0 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3288430947805802831592945274243979186788594945839409746998615161014305678542659659269422079042393855418709034708797598570239201813392702662667384725382488956603404378475618595038634253463701529933295364644538893687954178319024307203356187371139335 (-1470755689731775726251496311/388317625000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1595134160518150552731149639022930223157043170951966756896441613111270854542074890659472183570407732479741307452455857611108438236115863285580091666950557609301859228577211035578916324634887132219920306634947260588725455233126015203788822464893191 (-591274172707658855723095947/155327050000000000000000000:ℚ) true)))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2529096999387978948041601143838622597688320247046826755329668042202133033822663781426667987529539195895891279900165354788362889802176832767931509587531962807637056716932649705071317789696656291959354806096231580545295044061837949139341569356239112 (-739526730468063510781773729/194158812500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1040831836218252341746782110159896054852714384224901542646639573505364011414757914976914274716962455079267144126730415935500635342764705222017870590169636009295537038133422745909521251135610669850490301736393582637720403826344943808594674848583944 (-738810203931956172755951367/194158812500000000000000000:ℚ) true)))

private theorem packedTree4OK_packet1 : packedTree4_packet1.checkList model_packet1 (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true false).bisect 1 false false).bisect 0 false true).bisect 2 true true)=true := by
  decide +kernel

private def packedTree5_packet1 : ClippedChartTree 203 16 4 :=
  .split 2 true packedTree3_packet1 packedTree4_packet1

private theorem packedTree5OK_packet1 : packedTree5_packet1.checkList model_packet1 ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true false).bisect 1 false false).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree3OK_packet1,packedTree4OK_packet1⟩

private def packedTree6_packet1 : ClippedChartTree 203 16 4 :=
  .split 0 false packedTree2_packet1 packedTree5_packet1

private theorem packedTree6OK_packet1 : packedTree6_packet1.checkList model_packet1 (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true false).bisect 1 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree2OK_packet1,packedTree5OK_packet1⟩

private def packedTree7_packet1 : ClippedChartTree 203 16 4 :=
  .split 1 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2254783533200519071740092019429605573716856024393661966095227709540446297315755012300951353941054869032198196725362006939493518632067747231523429525459503549578864152245694672801715152858187875884241896052514611795303411492256773893932759214731520 (-1480876909186532158525272423/388317625000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1387778186384807131587037772940168720551406602630555573843451656382688032417511802195384063445140176760939878334346667978958390532116156272522660285344735757706873717188754564120091349252585393176571499828326665018825557274357072491217739837247744 (-5923878406104917279304739611/1553270500000000000000000000:ℚ) true)))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2165970477777658667687856426935311386817377319202610128303770279099009144009109728037323407337261837965127051035123412326499658758116227169349525733672114516735855096983853120196273255533273827574943837587134631732032475403746292563051656171516160 (-1475755230965991320406961089/388317625000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1454543634413869966258198438980426027666735590990203165457108225070144059191478330571628619894947758279528223817212704931798678291974826597305647867930342010229969350795873372751419056176992200824732191838169103095607126339399819622467117597466880 (-2956848760754941325302786791/776635250000000000000000000:ℚ) true)))

private theorem packedTree7OK_packet1 : packedTree7_packet1.checkList model_packet1 ((((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true false).bisect 1 false true).bisect 0 false false).bisect 2 true false).bisect 0 true false)=true := by
  decide +kernel

private def packedTree8_packet1 : ClippedChartTree 203 16 4 :=
  .leaf (decodeClippedLeaf 16 1023077049631866290143588313973936312757513417612526142143383088729576528496239598061439019372489654945686071678617847782895100139354909245341425265435563810612974377021619732365196011027665414170678653852848155644140839939841101727385141772554370 (-2950576116439336082055968691/776635250000000000000000000:ℚ) true)

private theorem packedTree8OK_packet1 : packedTree8_packet1.checkList model_packet1 ((((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true false).bisect 1 false true).bisect 0 false false).bisect 2 true false).bisect 0 true true)=true := by
  decide +kernel

private def packedTree9_packet1 : ClippedChartTree 203 16 4 :=
  .split 0 true packedTree7_packet1 packedTree8_packet1

private theorem packedTree9OK_packet1 : packedTree9_packet1.checkList model_packet1 (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true false).bisect 1 false true).bisect 0 false false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree7OK_packet1,packedTree8OK_packet1⟩

private def packedTree10_packet1 : ClippedChartTree 203 16 4 :=
  .split 0 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2071711894599234082779670333941381317542533916845814156867182819180587799449269257653476795620365788552023767288091794297337913622832514520918994667223688210891214817713088854133713123960408474820896101906351009192565640661355829689915920024195328 (-5931603076097087676110300673/1553270500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1407711512264754036210438292807591714182726305451173905521989309890322585984293856127902116039600400819137109694331224046805685910885824296031375120540515875987400330721163915952495066567234753368073067361836113180924751116685329939099637703753984 (-1482035674695861976945800393/388317625000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 961276381145915762716737360599162017356423189543298596550956006993037103115887299717759559855835847576595048234386343068512545037700890436481388065892799381994138968608524212898861493006792366492724104458366674319318030923618534740890649994641537 (-2963266471174656319675406859/776635250000000000000000000:ℚ) true))

private theorem packedTree10OK_packet1 : packedTree10_packet1.checkList model_packet1 (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true false).bisect 1 false true).bisect 0 false false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree11_packet1 : ClippedChartTree 203 16 4 :=
  .split 2 true packedTree9_packet1 packedTree10_packet1

private theorem packedTree11OK_packet1 : packedTree11_packet1.checkList model_packet1 ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true false).bisect 1 false true).bisect 0 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree9OK_packet1,packedTree10OK_packet1⟩

private def packedTree12_packet1 : ClippedChartTree 203 16 4 :=
  .split 0 true
  (.split 1 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1758924401884959502778615839042093364080999636150778447880754023681183059402346555113035592362896499656105394242625228854056209335253004976863003676957261514845145258062125997987797161307859934056437602677857014927751439901357878838181642453135623 (-1478877352966535212532531073/388317625000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 898977669285078405192103573797078849086912682834749842882202513296781854073939539085995280164426567193173322724514434900282179896353040405822046169844853780780453729026421744329029685447176595480567602641820020465720815094702610855260999832088839 (-1475208391254268289013090639/388317625000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1322352384130399952575905850735040204235880025568521175254874372052340050030887710434405980229107889335033439229106129080986253985779898447404305278863603892854858696657221555526503166490586083153853023341937147465667344284781825705418245639295239 (-5909652217698466589435777337/1553270500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 837982554245868800504085067589552156560864911297611571776076755549349378948746436876668227253793658779612572974247182240700421255395832019695123120894538291582973531166820626893176787789815488567495952809176299694055280295402014135964848187711752 (-2956610757336351821741546781/776635250000000000000000000:ℚ) true))

private theorem packedTree12OK_packet1 : packedTree12_packet1.checkList model_packet1 (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true false).bisect 1 false true).bisect 0 false true).bisect 2 true false)=true := by
  decide +kernel

private def packedTree13_packet1 : ClippedChartTree 203 16 4 :=
  .split 0 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 1534504900677082457096669612476464351582062002265935788994019704150055825052274336099762574016788070882628170780252531254553252612897323515360695935861846446969165201377672411287692652293437946391521684137528756583970145967641377909349654262870279 (-191862588300009544876131981/50105500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1064980805847936556821387135388829145651211478143982070827654783750838911465669642930029369997405350352059663591877489438320095118725070177863622037246912037196743507296414288526204838167893571054276508748571394790623030716395034296129759088242951 (-1480406640110096114025847671/388317625000000000000000000:ℚ) true)))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 877778410446276742243165126399747223245614476247766685387709661578667718932420410572916839893814186919554537769665450492453772715324096928948419090639451967461412854688546214329153681705904450022321054464576583466272686072686296216581684676768008 (-47471465590007244886085541/12426164000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 541047197921580046140507885117352071930843621814568439362946022142279274260017772303482285257403578223919534989025888857471002660167730259967011701105596491689622566984035950728075834612302818551815423904391462515371100725792366167511342441992456 (-367499451528253643170072917/97079406250000000000000000:ℚ) true)))

private theorem packedTree13OK_packet1 : packedTree13_packet1.checkList model_packet1 (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true false).bisect 1 false true).bisect 0 false true).bisect 2 true true)=true := by
  decide +kernel

private def packedTree14_packet1 : ClippedChartTree 203 16 4 :=
  .split 2 true packedTree12_packet1 packedTree13_packet1

private theorem packedTree14OK_packet1 : packedTree14_packet1.checkList model_packet1 ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true false).bisect 1 false true).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree12OK_packet1,packedTree13OK_packet1⟩

private def packedTree15_packet1 : ClippedChartTree 203 16 4 :=
  .split 0 false packedTree11_packet1 packedTree14_packet1

private theorem packedTree15OK_packet1 : packedTree15_packet1.checkList model_packet1 (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true false).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree11OK_packet1,packedTree14OK_packet1⟩

private def packedTree16_packet1 : ClippedChartTree 203 16 4 :=
  .split 1 false packedTree6_packet1 packedTree15_packet1

private theorem packedTree16OK_packet1 : packedTree16_packet1.checkList model_packet1 ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree6OK_packet1,packedTree15OK_packet1⟩

private def packedTree17 : ClippedChartTree 203 16 4 :=
  .split 2 true
  (.leaf (decodeClippedLeaf 16 2839117578675784332902464365080670031273858378178845854806921428710878437569364207496629228713497078046848603748352251214395642312997833187307668313860984328470827374835115275769106323396846404344345045695850798484674990995451892822242498852577540 (-59282669696315936103537/15532705000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3293786405272660942334646278855802633956634125572605597114035410497469762950330097891008828926069291022564937384667994200025147515051507933419541898816695003236961712065106404195174756074605682084338955428178454987612230246440035962969184560033921 (-36828772909210141270027473/9707940625000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2923086217425432697840850137963520333962802451311280378385789351151664082658850989353008922030779809160846190484757466175055839706649136932475528549967445463639289585588159911133801620448372724415745036887492009894080999438992576393758776144605444 (-118743952424813153481753561/31065410000000000000000000:ℚ) true)))

private theorem packedTree17OK : packedTree17.checkList model_packet1 ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true true).bisect 1 false false).bisect 0 false false)=true := by
  decide +kernel

private def packedTree18 : ClippedChartTree 203 16 4 :=
  .split 2 true
  (.leaf (decodeClippedLeaf 16 2552422781798379225818053014005635912262630197568677349975992808776106788934853178807683275429987503035917555806852156936019606179439611256497512583530388856495620725583300187517646328600327508971713948302807906237971710512040654076511140910235918 (-2936613455868575910911075253/776635250000000000000000000:ℚ) true))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2439467372666404145417818989940007242912572298231234778357184211799176559996903888021531889794590768544306119095806033056711204969286329119958055187581627212324305278864314449528885085744387955229063939612317588943901824947413868704883096740761863 (-738181781051104837187971461/194158812500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2335220312242976517612028745851343715385006888117102973802639560535705737416410125277822160310498531899482413695296782577617133930533529359469273717572670447412784257579691371340715848684370974470686525059989405184839685899774650698418411330228488 (-5924704901602009511441571363/1553270500000000000000000000:ℚ) true)))

private theorem packedTree18OK : packedTree18.checkList model_packet1 ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true true).bisect 1 false false).bisect 0 false true)=true := by
  decide +kernel

private def packedTree19 : ClippedChartTree 203 16 4 :=
  .split 0 false packedTree17 packedTree18

private theorem packedTree19OK : packedTree19.checkList model_packet1 (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true true).bisect 1 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree17OK,packedTree18OK⟩

private def packedTree20 : ClippedChartTree 203 16 4 :=
  .split 0 false
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2069981831370146715305715785123603563439964948039345389989606708413755896603763527673084919798684076807962968139337048221493843235735206344514524008625117739184109804398647084532508124544911374632152459375408382676656642950188720133795960774226176 (-5934553838344095904874938257/1553270500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1375865648365810648923345773970227249058224919099470533290117931851991978875425515883432942017452355010865500698426048488061326767342305829055601122054857240356386299428479735740463376929588395236679631611260468505151682636114593478661395187261570 (-1455299141933361543515207781/388317625000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1464410472489336012588693813293732014568321344417782065515299736967153484195816194020879563458305957545479687897492308594703302489828129918661282332077676254185894513567735835012995379910801705591768602357502623735885234077573307793847924377534734 (-184347955884518066908878669/48539703125000000000000000:ℚ) true))

private theorem packedTree20OK : packedTree20.checkList model_packet1 ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true true).bisect 1 false true).bisect 2 true false)=true := by
  decide +kernel

private def packedTree21 : ClippedChartTree 203 16 4 :=
  .split 0 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2393818927266850013807159246349437895516288802491306432354155011455315454546280760617488740643206621293535310641452846743836610018707775825528033603945542850794624232237787175722081944277737503135494600669241683894182320808850192563566662568747264 (-1476319977439371343120373403/388317625000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1838090585567845795565034117227633353929171516902062059915203969253772947840339292847925150557824505115370467271639601482346038491682436602046207691268471916822491810865537503798034974240053731590420652727430312971671486314883803048044134767530240 (-5918470807270684371513908241/1553270500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1465055993589687743853203205265108088378664019797283986847660201503782618751550141634773902377137514527138358236317906237459922429868754247922126617436328688205313149845140356877223897578349241004577196921656118562685997825356787200025815496638593 (-1479068711578985722072352349/388317625000000000000000000:ℚ) true))

private theorem packedTree21OK : packedTree21.checkList model_packet1 (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true true).bisect 1 false true).bisect 2 true true).bisect 0 false false)=true := by
  decide +kernel

private def packedTree22 : ClippedChartTree 203 16 4 :=
  .split 0 true
  (.leaf (decodeClippedLeaf 16 1391103598113892277950824519654012845318816016389275975148012692417618795978352426816929550490364680759647497965635393106239172070413607690315217354895227159605219092189248310721557919406612482961065815392437813320947694366601092046317063188713735 (-1486840469579956868023985553/388317625000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1092959924642957731428508584993361111851481803439991202120984193888043139900882666257689050176299618806757725432612186502649974191992375316220190601540149910377736918689072107659640429824777690185641058460675214591296117246030017799594879351505160 (-59418317019424931733657/15532705000000000000000:ℚ) true))

private theorem packedTree22OK : packedTree22.checkList model_packet1 (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true true).bisect 1 false true).bisect 2 true true).bisect 0 false true)=true := by
  decide +kernel

private def packedTree23 : ClippedChartTree 203 16 4 :=
  .split 0 false packedTree21 packedTree22

private theorem packedTree23OK : packedTree23.checkList model_packet1 ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true true).bisect 1 false true).bisect 2 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree21OK,packedTree22OK⟩

private def packedTree24 : ClippedChartTree 203 16 4 :=
  .split 2 true packedTree20 packedTree23

private theorem packedTree24OK : packedTree24.checkList model_packet1 (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true true).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree20OK,packedTree23OK⟩

private def packedTree25 : ClippedChartTree 203 16 4 :=
  .split 1 false packedTree19 packedTree24

private theorem packedTree25OK : packedTree25.checkList model_packet1 ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree19OK,packedTree24OK⟩

private def packedTree26 : ClippedChartTree 203 16 4 :=
  .split 1 true packedTree16_packet1 packedTree25

private theorem packedTree26OK : packedTree26.checkList model_packet1 (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree16OK_packet1,packedTree25OK⟩

private theorem tree_checked_packet1 : tree_packet1.check model_packet1 (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false)=true := by
  rw [show tree_packet1=packedTree26 from rfl]
  apply ClippedChartTree.check_of_checkList
  exact packedTree26OK

private theorem numeric310Signed330TailsG0S6CompactSplitPartTbjdkGrouped4Support16 (p : ℝ) (hL : (100211/32000 : ℝ)≤p) (hU : p≤(10041/3200 : ℝ)) (X : Matrix3)
    (chart : ChartFacts model_packet1.core.parameters p X model_packet1.core.orders model_packet1.core.signs)
    (mainPos : ∀ i,0<signedPair X model_packet1.core.signs i (model_packet1.core.orders i 0))
    (bank : ∀ j,(model_packet1.bank j).eval (chartPoint p X)≤(model_packet1.bank j).bound)
    (ranges : (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).Contains X model_packet1.core.orders model_packet1.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(100211/32000 : ℝ) by norm_num).trans_le hL
  have hCore : ChartReplayFacts model_packet1.core p (100211/32000:ℚ) (10041/3200:ℚ) (10041/6841:ℚ) supportGrid310SharedP10041D3200N128 X := by
    refine ⟨chart,pPositive,by norm_num,by norm_num,(by simpa using hL),(by simpa using hU),by norm_num,by norm_num,
      by norm_num,by decide,supportGridValid310SharedP10041D3200N128,support_checked_packet1,(fun j => Fin.elim0 j),mainPos,?_⟩
    simp only [model_packet1,asRow,Row.eval]
    simp
  exact tree_packet1.sound ⟨hCore,cap_checked_packet1,bank⟩ ranges tree_checked_packet1


end HlawkaSchatten.MiddlePrimal
end


open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalConstruction HlawkaSchatten.MiddlePrimal HlawkaSchatten.LinearCertificate HlawkaSchatten.DiagonalCutoff6

theorem solution :
  (∀ (p : ℝ) (hL : (100211/32000 : ℝ)≤p) (hU : p≤(10041/3200 : ℝ)) (X : Matrix3)
    (chart : ChartFacts (⟨(353657822029/310654100000:ℚ),(3696547985829/1553270500000:ℚ),(877/1250:ℚ),(1238738401323/5000000000000:ℚ),(1724778898959/10000000000000:ℚ)⟩ : ChartParameters) p X (![![0,1,2],![1,0,2],![2,0,1]] : Fin 3 → Fin 3 → Fin 3) (![![true,true,true],![true,true,false],![true,true,true]] : Fin 3 → Fin 3 → Bool))
    (mainPos : ∀ i,0<signedPair X (![![true,true,true],![true,true,false],![true,true,true]] : Fin 3 → Fin 3 → Bool) i ((![![0,1,2],![1,0,2],![2,0,1]] : Fin 3 → Fin 3 → Fin 3) i 0))
    (bank : ∀ j,((![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(3/100:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(3/100:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(3/100:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(1/4:ℚ),(-1:ℚ),(0:ℚ),(1/4:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 4 → HlawkaSchatten.LinearCertificate.Row 16) j).eval (chartPoint p X)≤((![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(3/100:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(3/100:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(3/100:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(1/4:ℚ),(-1:ℚ),(0:ℚ),(1/4:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 4 → HlawkaSchatten.LinearCertificate.Row 16) j).bound)
    (ranges : (((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).Contains X (![![0,1,2],![1,0,2],![2,0,1]] : Fin 3 → Fin 3 → Fin 3) (![![true,true,true],![true,true,false],![true,true,true]] : Fin 3 → Fin 3 → Bool)),
False) ∧
  (∀ (p : ℝ) (hL : (100211/32000 : ℝ)≤p) (hU : p≤(10041/3200 : ℝ)) (X : Matrix3)
    (chart : ChartFacts (⟨(353657822029/310654100000:ℚ),(3696547985829/1553270500000:ℚ),(877/1250:ℚ),(1238738401323/5000000000000:ℚ),(1724778898959/10000000000000:ℚ)⟩ : ChartParameters) p X (![![0,1,2],![1,0,2],![2,0,1]] : Fin 3 → Fin 3 → Fin 3) (![![true,true,true],![true,true,false],![true,true,true]] : Fin 3 → Fin 3 → Bool))
    (mainPos : ∀ i,0<signedPair X (![![true,true,true],![true,true,false],![true,true,true]] : Fin 3 → Fin 3 → Bool) i ((![![0,1,2],![1,0,2],![2,0,1]] : Fin 3 → Fin 3 → Fin 3) i 0))
    (bank : ∀ j,((![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(3/100:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(3/100:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(3/100:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(1/4:ℚ),(-1:ℚ),(0:ℚ),(1/4:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 4 → HlawkaSchatten.LinearCertificate.Row 16) j).eval (chartPoint p X)≤((![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(3/100:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(3/100:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(3/100:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(1/4:ℚ),(-1:ℚ),(0:ℚ),(1/4:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 4 → HlawkaSchatten.LinearCertificate.Row 16) j).bound)
    (ranges : (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).Contains X (![![0,1,2],![1,0,2],![2,0,1]] : Fin 3 → Fin 3 → Fin 3) (![![true,true,true],![true,true,false],![true,true,true]] : Fin 3 → Fin 3 → Bool)),
False) :=
  ⟨@HlawkaSchatten.MiddlePrimal.numeric310Signed330TailsG0S6CompactSplitPartTbiGrouped4Support16, @HlawkaSchatten.MiddlePrimal.numeric310Signed330TailsG0S6CompactSplitPartTbjdkGrouped4Support16⟩

#print axioms solution
