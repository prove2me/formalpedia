-- Prove2me | solution 1 for Hlawka310.collision_cases_Split196S3Td
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-12-02T21:10:49.830123+00:00
-- url     : https://prove2.me/submissions/7073097e-582f-429a-8947-cd12e094799b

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

private theorem supportGridValid310SharedP16D5N128 : supportGrid310SharedP16D5N128.Valid (16/11:ℚ) (16/11:ℚ) := by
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

private def supportWords : Array ℕ := #[491367115641984937653829016646870274556665275400290243356645412952969058856002699455549390111909498560588085623265191428851817563585911541017557629114256328235455085714290457994235936103939055087788863165863199051998357083808942904816730010141543576236583548299949546568327369578747849392276478365291743469120247273099278432694206105324642245513206559096328999443387736052265734999297827666125110484924975764083158,
  840574725294907761003404164295460432542897348028648209325068460645046872833720432651843670184941823279148872489021437116217621226263015061193461464923097312637370637438683069851615121283485227390401875908171578410578002115092038790061075917805959112393995205084623137110130392531489865876281650303659931087702356076988662578124583158818139996526959368148326353365907375394018882488944257150540782786310542609115355,
  865713038612369989904587263754835699302640557783586814875144634802958026782305083966999164657072301875824500649094953938596602489633355900487593789922256416273756930367945384743246633800482195622745953538240286444349925916917757418331245678760229794876397317489252186669393664183375777850786456419392271984672293071221195975339821450517587840582347360532213409854848591208548790017984638282730912494254712991403244,
  881812647948477672879105119186260864797103225836112783441343453632618140883955383505078409584869967491112789784329392432984915101275368133171936963587990740826106461897920950120757347332178508781507015401977489071727964771874253429175558024210031541237019592392823730942606567457453559146397430567488143927973809427227006536078080214212139018772886636125964272818509729679435401466441580994499405103600227485158430,
  614631572430673222555815104686559638395613618816160383884956905749995217770199856589805516593621994333566031327418725954325695739667927763795454627723868763465759150484993157757316048669891953636311121876849511523485941617548988670109281590287241424288528121993423921976035415948315625898694407672972928641189313082612737063340294247472130356901894585574799951629870404253469011231483552654763290777150914796602871,
  726042050206986818088824801250471706641517890985651253473813132561871775940658657968033564405714896161734135445867719995458036321201113711435430021661552182921033667187907094180332878620568127004676378096141187481146534351615633281891533743382862499280554672921213895746329581299361373470613914543551122968137275135235140865131022608617285683773114143159108328928058644810103170538218352639729360308852194275802138,
  414862468839687497352989359102663942717516078959850806522907719115330811962312563987562011748818769019062959271526225322876307419181127414242855078821299934230083976671857952539699170369630678540031395310234815818691593146848690680601238572627708858695832369243489683753789762660140881304481944486760547985291716076748302424364572638393445329912269755462449346484146196561686713621371793192347828109821593633886890,
  740405169268715581773814268543125127601209470617498245941353413348772356725089126171375449862739064594394262769493703975692169327086154942729915454602953530044899664699743688607600799454833825538908387028887334094766657208067791022009380193892624555129212472032894477696949660950505720971457747699937694303163676806407685563763950210215585214613709831531746395935390023330055383943880923480688092389117856722095252,
  590845319857377077248218593976638164984520575597085218375609373613315528943347113758248769010577784995286310420318523387986401429998972557581889135701037807573489655873595421268751110636745401219438464843172]

private def model : ClippedChartReplay 128 136 23 4 where
  core := ⟨⟨(74512619/65100000:ℚ),(256391473/108500000:ℚ),(877/1250:ℚ),(246134953621/1000000000000:ℚ),(42795567639/250000000000:ℚ)⟩,![![0,1,2],![0,2,1],![1,0,2]],![![true,true,true],![true,true,true],![true,true,false]],
    (fun j => decodeChartSupport supportGrid310SharedP16D5N128 (by decide) (16/11:ℚ) supportWords[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(666645432361/625000000000:ℚ),(0:ℚ),(0:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(344697336871/5000000000000:ℚ),(40203697613/625000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(1518146796743/2000000000000:ℚ),(2013702761249/5000000000000:ℚ),(265472543203/1250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(4011702347/250000000000:ℚ),(19887659933/1250000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(973553671007/1000000000000:ℚ),(304580313401/2500000000000:ℚ),(40203697613/625000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(3/4:ℚ),(1:ℚ)⟩,⟨(2877560714479/5000000000000:ℚ),(71394701679/156250000000:ℚ),(962197476339/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3579740796891/5000000000000:ℚ),(2013702761249/5000000000000:ℚ),(298628512549/1000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(4114022568767/5000000000000:ℚ),(1058326099669/2500000000000:ℚ),(40203697613/625000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(4126287366729/5000000000000:ℚ),(65762106293/156250000000:ℚ),(25049402239/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(3996654377497/5000000000000:ℚ),(65762106293/156250000000:ℚ),(284315380703/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(3930830838097/5000000000000:ℚ),(149491738931/500000000000:ℚ),(81859240767/312500000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(6305305560377/10000000000000:ℚ),(633122033297/1250000000000:ℚ),(81859240767/312500000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(4261469141503/5000000000000:ℚ),(393689468341/1250000000000:ℚ),(284315380703/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(7227791931497/10000000000000:ℚ),(633122033297/1250000000000:ℚ),(6050960643/78125000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(66122901403/80000000000:ℚ),(2013702761249/5000000000000:ℚ),(6050960643/78125000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(527121500857/625000000000:ℚ),(2013702761249/5000000000000:ℚ),(43736028563/1000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(273719829389/312500000000:ℚ),(198207849553/625000000000:ℚ),(40203697613/625000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8895152651119/10000000000000:ℚ),(149491738931/500000000000:ℚ),(276256877347/5000000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(3698186634917/5000000000000:ℚ),(633122033297/1250000000000:ℚ),(43736028563/1000000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(7048878598757/10000000000000:ℚ),(71394701679/156250000000:ℚ),(265472543203/1250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(344697336871/5000000000000:ℚ),(40203697613/625000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3579740796891/5000000000000:ℚ),(2013702761249/5000000000000:ℚ),(298628512549/1000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(3579740796891/5000000000000:ℚ),(318521574309/500000000000:ℚ),(40203697613/625000000000:ℚ)⟩⟩]
  capPower := ![![⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩],![⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(1010143301691/2500000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(1010143301691/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1010143301691/2500000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(126914436931/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩],![⟨(1010143301691/2500000000000:ℚ),(1010143301691/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1010143301691/2500000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(1010143301691/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(140820384783/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(140820384783/1250000000000:ℚ)⟩],![⟨(140820384783/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩],![⟨(140820384783/1250000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(140820384783/1250000000000:ℚ)⟩],![⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(1010143301691/2500000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(1010143301691/2500000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(1010143301691/2500000000000:ℚ)⟩],![⟨(1010143301691/2500000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(1010143301691/2500000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(1010143301691/2500000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(1010143301691/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1010143301691/2500000000000:ℚ)⟩],![⟨(140820384783/1250000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(140820384783/1250000000000:ℚ)⟩],![⟨(1010143301691/2500000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(140820384783/1250000000000:ℚ)⟩],![⟨(140820384783/1250000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(140820384783/1250000000000:ℚ)⟩],![⟨(140820384783/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(140820384783/1250000000000:ℚ)⟩],![⟨(140820384783/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(140820384783/1250000000000:ℚ)⟩],![⟨(140820384783/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(140820384783/1250000000000:ℚ)⟩],![⟨(1010143301691/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(140820384783/1250000000000:ℚ)⟩],![⟨(1010143301691/2500000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(1010143301691/2500000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(1010143301691/2500000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(1010143301691/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1010143301691/2500000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(140820384783/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩]]
  bank := ![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)]

private def tree : ClippedChartTree 136 23 4 :=
  .split 1 true
  (.split 1 false
  (.split 2 true
  (.split 2 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2899692035773232469081343300410504947015385726737540630935856265514974569668339201239888712825272440889753337815865441812373122638920968240852606918928238590523860804095199421894443497206703265897781667382626226624797620455459063278948905179512962 (-1185025688451224735329/310000000000000000000:ℚ) true))
  (.split 0 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3240389987571413917753045766983730539471543016950764773706232422474497902772940609527074649575655347977439205027058540886386533683159970679111502920988024178260770619716204416659321856335074829566927625701711456964000183895303237745830161583800450 (-101235244119285297449031/27125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2399500205798321000484276688359464017587748732366782063215184852137538931872745021715528603545497668763748361435342928239718244634260898145463291020174549746122921964365103435111167511961659570812259707652134132994407283647100818199298871813996674 (-419287989959157469312923/108500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3217157244799897407886349417593413640738442260572957796476958772092238603031572884380994970528358316567561761323350650366046987454241688924059767232818684293730700060849052808551310250692614778805273265900047253267593928256948650304131253393506565 (-58368933501387464556999/15500000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 1981190577228850351435747702290633214745770583941528994585613406226523961210267624727604408999468880021811038128276591621282342868923089239792925040016112710731149594867997331119267813230941996563438490531285397331010060766536138266075870477500678 (-1836239831243393238143/484375000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2028873392156785379876687897467771693304385381519470023491120011205430774360396703133421738021491285530163824741006246692022534302657580667574945188745978337913444024777989458925149145736864750294622104101572002824909172862657320504452063270748290 (-100145914422807277824577/27125000000000000000000:ℚ) true)))
  (.split 2 true
  (.split 2 false
  (.split 0 false
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 1211088566909866275084783431670252434440690871350681755936974910744053125991198266919750699108622536975824430581856398684584201736116665598619792835934803233728149372651807764645579738613233750353081707232817080093567981076721551837899682236027010 (-209040339380247280843153/54250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1260399445283611215504769933271081613969305585449640237955534291620289342373972849824592102468343651396065235627089014302057342361412693330933080836033445500750436941496283303988130329310361017949526736064061900204178337358280075480542685817348226 (-417917257311783941489159/108500000000000000000000:ℚ) true)))
  (.split 0 true
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 908811115194517048822765510943516606386015140171879016415919136641040973842081522504139885527413087324654714158394290165996797939291236233817006911909865571419505732293548761070806301721872745496182870076734422835284122527648340971926380211548426 (-209800838482148108781303/54250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 733196608859152785654650332679289279888537080568478805804648450436819991062539483625614756477714823775567539101093739893004215593720156135757961009771231331211613458735350728673493518495273590689576198478624355783170523824408793621546154234327307 (-416208074235966935076019/108500000000000000000000:ℚ) true)))
  (.split 0 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 510884226258997369225551788041074869840463528830866049894691407759166287857906005488528371399812644886802322612203939316271660069460044151930492835063344942698080929512797318551977807134863783554965698844246316800330351409014906856553287787282698 (-29750286597635476100279/7750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1064564393555989582273294664664708094219129568240188418010295777797657977872612154719210392255363628579098773556359114036817436294080855415671478914340719599263049675367906998257225289226306762122682423699569565460124646574826117249572790102102282 (-209375136328462164682669/54250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 682961350937718368156191882490762956923247142563259300082551833810224012298835696174933355312952998226065089737707268897400600516818878146445147588304886878331059442614186604179529768041779037510756357994192400425391718336464116781454015091589387 (-29973243547044618751331/7750000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 1101808744452428405852283276812965614159552980955808764709252696187932786926037620965807006532350033161167064900021734075464446571603336326100556995804827466960145486806832024460880874934344845188516552617101436534373317719709259512407513058496773 (-209361201549710006704743/54250000000000000000000:ℚ) true))))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 1545389678877749112329559403998891103408799090001138675708590857564735139482423073990564117766564970037998497912287523159990651658558492405666921002993062919200320612970554868481506311755564228237508738016032986810291806117222761310563226936987778 (-41852039144508983679633/10850000000000000000000:ℚ) true))
  (.split 0 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1450975282955818901446795211485499511530651403791731035148946683776551384647884019475258583515094667838329542482448291716581212085371175194657145959036878593746576479214582716783844667118792275936211876456695363813629133670607687753233291810578562 (-13475453715753219187689/3500000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 1220570222964108115656813130074776284286416734312584623694068436074397917792745546995173983948826006313202151547469890674806686861383998132109570976389872455671240997019849009543489927548646573311184104486465494772170403592679348289505705060479242 (-3378191334606533515331/875000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1038894309180736195968892076865345120275357476050956720153318586034105105642486751227288732929466755684217642606104603013442803314338357402991429972915557463849032603758596717514145603875410876285391639097988229398688694223984532966698965412716673 (-209475695941287185278847/54250000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 2514604148158909130652378196779911921273104896571333681805948701808283104092258031122214614104724775558721614359484085695668300716374374056138137025281856791234649123279312996639899515512528888846834179651804204138674102631491613594886872073482370 (-3218780676391366920307/847656250000000000000:ℚ) true)))))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 1381530829893689174484699811373552154508931933725591550335166498103113390572464317630082439291720831927824686783190825849359639288478199130253649398141868034327863769738104796633415174970781643410541857539386056079055501569556073268790941772988546 (-1302154671382104818867/339062500000000000000:ℚ) true))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 622612382125213909753245087395647746400870813804879000799494073259444049950625411981075409564016271928350648280349318475937806041421998456999296669968585437496299293777290109779560384785155944203125046336846940367709855715314513576108189678481538 (-8388554157187864553661/2170000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2049249281447783715836746802034379760639051444379923144195427242303833917754001612558218029317545929795064541351146800958035260760865920577334895081932155995953670459769419094908785764178515912217971074225066237163405451282535310190949064439197826 (-50763767743412276449623/13562500000000000000000:ℚ) true))))))
  (.split 2 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2312410519543182987038326361762851816341319515439722038872424410425474317074855718042119026909149459822588458646740078878333120014646935328079301100379878079335525326828806206304380765512633697013858564773878523282401340684021298440979407626690690 (-844349852468149091311/218750000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 110305681568358494173451890295700958203937006017641633459503404491312353497255822266264218533388338589176279070757966820645023749097052545921066450536318468788059928037806134065374328403313560980543843682787283213587639133722759709414366239867157 (-26061353597707230191231/6781250000000000000000:ℚ) true))
  (.split 0 true
  (.split 2 true
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 1580691762195160139104097757484786801473749044424057315817924512563891322710499091100769843224545401652613399906879638363036801347425578775465554840533587862764427541022603551563856751482984929307996985306465883832073109724772904457397233774838026 (-104731242102110599742013/27125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 974389057575105575828248750318581943188048728926474667271818901675562359298808943284519210325186522135218445453664489766142425622028516233985140993416753858387653394050398492560460511759814462268147634350619855769970300048566884460743580690948363 (-41909839712203192048843/10850000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1553760407261768636749784922331936375355470153199115842493118333401240009321256286149981280620969899273362300565826976065967567213669555781927493718933490817531943214881761905672411854957273541468212728122988870795647873897575498705052262783938690 (-207851289393900690384767/54250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1511674244385255812859923127045008114872062599525119146299573012957437991663455286930567938910750000452567169696113419047311584115314777594822098066007854888345821433880017556648355603968613866944890496248761511289610920618528845120126567089426562 (-3711655687985731211901/968750000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 269402812886332177746333171322124373305915896813418081577337518493992657177978164272905845499069175419270985405053492342018086376756089240380281322565177338326449787895866550994838867313936071037482097688717509640276965823983823329373291181203585 (-104243092957795960094561/27125000000000000000000:ℚ) true)))))
  (.leaf (decodeClippedLeaf 16 187778215632223507023459735702399395557365880345518648873100666218337746598252413927579750863804398195880814491675159056918752353946387544107485677280264415552721791091848857492713638719487787780541835112565235442882210514997161739789067666931974 (-14819815591884389927341/3875000000000000000000:ℚ) true)))

private theorem cap_checked : ∀ j,ClippedCapPowers.Valid (model.capPower j) (model.caps j) (63/20:ℚ) := by
  decide +kernel

private def supportIndex {n : ℕ} (start : ℕ) (bound : start+n≤136) (j : Fin n) :
    Fin 136 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le bound⟩

private theorem supportThrough64 : ∀ j : Fin 64,((model.core.support (supportIndex 0 (by decide) j)).witness).Valid supportGrid310SharedP16D5N128 (16/11:ℚ) := by
  decide +kernel

private theorem supportThrough128 : ∀ j : Fin 64,((model.core.support (supportIndex 64 (by decide) j)).witness).Valid supportGrid310SharedP16D5N128 (16/11:ℚ) := by
  decide +kernel

private theorem supportThrough136 : ∀ j : Fin 8,((model.core.support (supportIndex 128 (by decide) j)).witness).Valid supportGrid310SharedP16D5N128 (16/11:ℚ) := by
  decide +kernel

private theorem support_checked : ∀ j,((model.core.support j).witness).Valid supportGrid310SharedP16D5N128 (16/11:ℚ) := by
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
  by_cases h136 : j.val<136
  · let offset : Fin 8 := ⟨j.val-128,by omega⟩
    have atIndex : supportIndex 128 (by decide) offset=j := by
      apply Fin.ext
      change 128+(j.val-128)=j.val
      omega
    have valid := supportThrough136 offset
    rwa [atIndex] at valid
  omega

private def packedTree0 : ClippedChartTree 136 23 4 :=
  .split 0 false
  (.leaf (decodeClippedLeaf 16 2899692035773232469081343300410504947015385726737540630935856265514974569668339201239888712825272440889753337815865441812373122638920968240852606918928238590523860804095199421894443497206703265897781667382626226624797620455459063278948905179512962 (-1185025688451224735329/310000000000000000000:ℚ) true))
  (.split 0 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3240389987571413917753045766983730539471543016950764773706232422474497902772940609527074649575655347977439205027058540886386533683159970679111502920988024178260770619716204416659321856335074829566927625701711456964000183895303237745830161583800450 (-101235244119285297449031/27125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2399500205798321000484276688359464017587748732366782063215184852137538931872745021715528603545497668763748361435342928239718244634260898145463291020174549746122921964365103435111167511961659570812259707652134132994407283647100818199298871813996674 (-419287989959157469312923/108500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3217157244799897407886349417593413640738442260572957796476958772092238603031572884380994970528358316567561761323350650366046987454241688924059767232818684293730700060849052808551310250692614778805273265900047253267593928256948650304131253393506565 (-58368933501387464556999/15500000000000000000000:ℚ) true)))

private theorem packedTree0OK : packedTree0.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 1 false false).bisect 2 true false).bisect 2 false false)=true := by
  decide +kernel

private def packedTree1 : ClippedChartTree 136 23 4 :=
  .leaf (decodeClippedLeaf 16 1981190577228850351435747702290633214745770583941528994585613406226523961210267624727604408999468880021811038128276591621282342868923089239792925040016112710731149594867997331119267813230941996563438490531285397331010060766536138266075870477500678 (-1836239831243393238143/484375000000000000000:ℚ) true)

private theorem packedTree1OK : packedTree1.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 1 false false).bisect 2 true false).bisect 2 false true)=true := by
  decide +kernel

private def packedTree2 : ClippedChartTree 136 23 4 :=
  .split 2 false packedTree0 packedTree1

private theorem packedTree2OK : packedTree2.check model (((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 1 false false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree0OK,packedTree1OK⟩

private def packedTree3 : ClippedChartTree 136 23 4 :=
  .leaf (decodeClippedLeaf 16 2028873392156785379876687897467771693304385381519470023491120011205430774360396703133421738021491285530163824741006246692022534302657580667574945188745978337913444024777989458925149145736864750294622104101572002824909172862657320504452063270748290 (-100145914422807277824577/27125000000000000000000:ℚ) true)

private theorem packedTree3OK : packedTree3.check model (((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 1 false false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree4 : ClippedChartTree 136 23 4 :=
  .split 2 true packedTree2 packedTree3

private theorem packedTree4OK : packedTree4.check model ((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 1 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree2OK,packedTree3OK⟩

private def packedTree5 : ClippedChartTree 136 23 4 :=
  .split 1 true
  (.leaf (decodeClippedLeaf 16 1211088566909866275084783431670252434440690871350681755936974910744053125991198266919750699108622536975824430581856398684584201736116665598619792835934803233728149372651807764645579738613233750353081707232817080093567981076721551837899682236027010 (-209040339380247280843153/54250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1260399445283611215504769933271081613969305585449640237955534291620289342373972849824592102468343651396065235627089014302057342361412693330933080836033445500750436941496283303988130329310361017949526736064061900204178337358280075480542685817348226 (-417917257311783941489159/108500000000000000000000:ℚ) true))

private theorem packedTree5OK : packedTree5.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 1 false true).bisect 2 true false).bisect 2 false false).bisect 0 false false)=true := by
  decide +kernel

private def packedTree6 : ClippedChartTree 136 23 4 :=
  .split 0 false
  (.leaf (decodeClippedLeaf 16 908811115194517048822765510943516606386015140171879016415919136641040973842081522504139885527413087324654714158394290165996797939291236233817006911909865571419505732293548761070806301721872745496182870076734422835284122527648340971926380211548426 (-209800838482148108781303/54250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 733196608859152785654650332679289279888537080568478805804648450436819991062539483625614756477714823775567539101093739893004215593720156135757961009771231331211613458735350728673493518495273590689576198478624355783170523824408793621546154234327307 (-416208074235966935076019/108500000000000000000000:ℚ) true))

private theorem packedTree6OK : packedTree6.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 1 false true).bisect 2 true false).bisect 2 false false).bisect 0 false true).bisect 0 true false).bisect 1 true false)=true := by
  decide +kernel

private def packedTree7 : ClippedChartTree 136 23 4 :=
  .split 0 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 510884226258997369225551788041074869840463528830866049894691407759166287857906005488528371399812644886802322612203939316271660069460044151930492835063344942698080929512797318551977807134863783554965698844246316800330351409014906856553287787282698 (-29750286597635476100279/7750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1064564393555989582273294664664708094219129568240188418010295777797657977872612154719210392255363628579098773556359114036817436294080855415671478914340719599263049675367906998257225289226306762122682423699569565460124646574826117249572790102102282 (-209375136328462164682669/54250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 682961350937718368156191882490762956923247142563259300082551833810224012298835696174933355312952998226065089737707268897400600516818878146445147588304886878331059442614186604179529768041779037510756357994192400425391718336464116781454015091589387 (-29973243547044618751331/7750000000000000000000:ℚ) true))

private theorem packedTree7OK : packedTree7.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 1 false true).bisect 2 true false).bisect 2 false false).bisect 0 false true).bisect 0 true false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree8 : ClippedChartTree 136 23 4 :=
  .split 1 true packedTree6 packedTree7

private theorem packedTree8OK : packedTree8.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 1 false true).bisect 2 true false).bisect 2 false false).bisect 0 false true).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree6OK,packedTree7OK⟩

private def packedTree9 : ClippedChartTree 136 23 4 :=
  .leaf (decodeClippedLeaf 16 1101808744452428405852283276812965614159552980955808764709252696187932786926037620965807006532350033161167064900021734075464446571603336326100556995804827466960145486806832024460880874934344845188516552617101436534373317719709259512407513058496773 (-209361201549710006704743/54250000000000000000000:ℚ) true)

private theorem packedTree9OK : packedTree9.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 1 false true).bisect 2 true false).bisect 2 false false).bisect 0 false true).bisect 0 true true)=true := by
  decide +kernel

private def packedTree10 : ClippedChartTree 136 23 4 :=
  .split 0 true packedTree8 packedTree9

private theorem packedTree10OK : packedTree10.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 1 false true).bisect 2 true false).bisect 2 false false).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree8OK,packedTree9OK⟩

private def packedTree11 : ClippedChartTree 136 23 4 :=
  .split 0 false packedTree5 packedTree10

private theorem packedTree11OK : packedTree11.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 1 false true).bisect 2 true false).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree5OK,packedTree10OK⟩

private def packedTree12 : ClippedChartTree 136 23 4 :=
  .leaf (decodeClippedLeaf 16 1545389678877749112329559403998891103408799090001138675708590857564735139482423073990564117766564970037998497912287523159990651658558492405666921002993062919200320612970554868481506311755564228237508738016032986810291806117222761310563226936987778 (-41852039144508983679633/10850000000000000000000:ℚ) true)

private theorem packedTree12OK : packedTree12.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 1 false true).bisect 2 true false).bisect 2 false true).bisect 0 false false)=true := by
  decide +kernel

private def packedTree13 : ClippedChartTree 136 23 4 :=
  .split 0 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1450975282955818901446795211485499511530651403791731035148946683776551384647884019475258583515094667838329542482448291716581212085371175194657145959036878593746576479214582716783844667118792275936211876456695363813629133670607687753233291810578562 (-13475453715753219187689/3500000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 1220570222964108115656813130074776284286416734312584623694068436074397917792745546995173983948826006313202151547469890674806686861383998132109570976389872455671240997019849009543489927548646573311184104486465494772170403592679348289505705060479242 (-3378191334606533515331/875000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1038894309180736195968892076865345120275357476050956720153318586034105105642486751227288732929466755684217642606104603013442803314338357402991429972915557463849032603758596717514145603875410876285391639097988229398688694223984532966698965412716673 (-209475695941287185278847/54250000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 2514604148158909130652378196779911921273104896571333681805948701808283104092258031122214614104724775558721614359484085695668300716374374056138137025281856791234649123279312996639899515512528888846834179651804204138674102631491613594886872073482370 (-3218780676391366920307/847656250000000000000:ℚ) true))

private theorem packedTree13OK : packedTree13.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 1 false true).bisect 2 true false).bisect 2 false true).bisect 0 false true)=true := by
  decide +kernel

private def packedTree14 : ClippedChartTree 136 23 4 :=
  .split 0 false packedTree12 packedTree13

private theorem packedTree14OK : packedTree14.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 1 false true).bisect 2 true false).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree12OK,packedTree13OK⟩

private def packedTree15 : ClippedChartTree 136 23 4 :=
  .split 2 false packedTree11 packedTree14

private theorem packedTree15OK : packedTree15.check model (((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 1 false true).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree11OK,packedTree14OK⟩

private def packedTree16 : ClippedChartTree 136 23 4 :=
  .split 0 false
  (.leaf (decodeClippedLeaf 16 1381530829893689174484699811373552154508931933725591550335166498103113390572464317630082439291720831927824686783190825849359639288478199130253649398141868034327863769738104796633415174970781643410541857539386056079055501569556073268790941772988546 (-1302154671382104818867/339062500000000000000:ℚ) true))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 622612382125213909753245087395647746400870813804879000799494073259444049950625411981075409564016271928350648280349318475937806041421998456999296669968585437496299293777290109779560384785155944203125046336846940367709855715314513576108189678481538 (-8388554157187864553661/2170000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2049249281447783715836746802034379760639051444379923144195427242303833917754001612558218029317545929795064541351146800958035260760865920577334895081932155995953670459769419094908785764178515912217971074225066237163405451282535310190949064439197826 (-50763767743412276449623/13562500000000000000000:ℚ) true)))

private theorem packedTree16OK : packedTree16.check model (((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 1 false true).bisect 2 true true)=true := by
  decide +kernel

private def packedTree17 : ClippedChartTree 136 23 4 :=
  .split 2 true packedTree15 packedTree16

private theorem packedTree17OK : packedTree17.check model ((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree15OK,packedTree16OK⟩

private def packedTree18 : ClippedChartTree 136 23 4 :=
  .split 1 false packedTree4 packedTree17

private theorem packedTree18OK : packedTree18.check model (((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree4OK,packedTree17OK⟩

private def packedTree19 : ClippedChartTree 136 23 4 :=
  .leaf (decodeClippedLeaf 16 2312410519543182987038326361762851816341319515439722038872424410425474317074855718042119026909149459822588458646740078878333120014646935328079301100379878079335525326828806206304380765512633697013858564773878523282401340684021298440979407626690690 (-844349852468149091311/218750000000000000000:ℚ) true)

private theorem packedTree19OK : packedTree19.check model (((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true true).bisect 2 false false).bisect 0 false false)=true := by
  decide +kernel

private def packedTree20 : ClippedChartTree 136 23 4 :=
  .leaf (decodeClippedLeaf 16 110305681568358494173451890295700958203937006017641633459503404491312353497255822266264218533388338589176279070757966820645023749097052545921066450536318468788059928037806134065374328403313560980543843682787283213587639133722759709414366239867157 (-26061353597707230191231/6781250000000000000000:ℚ) true)

private theorem packedTree20OK : packedTree20.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true true).bisect 2 false false).bisect 0 false true).bisect 1 false false)=true := by
  decide +kernel

private def packedTree21 : ClippedChartTree 136 23 4 :=
  .split 2 true
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 1580691762195160139104097757484786801473749044424057315817924512563891322710499091100769843224545401652613399906879638363036801347425578775465554840533587862764427541022603551563856751482984929307996985306465883832073109724772904457397233774838026 (-104731242102110599742013/27125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 974389057575105575828248750318581943188048728926474667271818901675562359298808943284519210325186522135218445453664489766142425622028516233985140993416753858387653394050398492560460511759814462268147634350619855769970300048566884460743580690948363 (-41909839712203192048843/10850000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1553760407261768636749784922331936375355470153199115842493118333401240009321256286149981280620969899273362300565826976065967567213669555781927493718933490817531943214881761905672411854957273541468212728122988870795647873897575498705052262783938690 (-207851289393900690384767/54250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1511674244385255812859923127045008114872062599525119146299573012957437991663455286930567938910750000452567169696113419047311584115314777594822098066007854888345821433880017556648355603968613866944890496248761511289610920618528845120126567089426562 (-3711655687985731211901/968750000000000000000:ℚ) true))

private theorem packedTree21OK : packedTree21.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true true).bisect 2 false false).bisect 0 false true).bisect 1 false true).bisect 0 true false)=true := by
  decide +kernel

private def packedTree22 : ClippedChartTree 136 23 4 :=
  .leaf (decodeClippedLeaf 16 269402812886332177746333171322124373305915896813418081577337518493992657177978164272905845499069175419270985405053492342018086376756089240380281322565177338326449787895866550994838867313936071037482097688717509640276965823983823329373291181203585 (-104243092957795960094561/27125000000000000000000:ℚ) true)

private theorem packedTree22OK : packedTree22.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true true).bisect 2 false false).bisect 0 false true).bisect 1 false true).bisect 0 true true)=true := by
  decide +kernel

private def packedTree23 : ClippedChartTree 136 23 4 :=
  .split 0 true packedTree21 packedTree22

private theorem packedTree23OK : packedTree23.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true true).bisect 2 false false).bisect 0 false true).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree21OK,packedTree22OK⟩

private def packedTree24 : ClippedChartTree 136 23 4 :=
  .split 1 false packedTree20 packedTree23

private theorem packedTree24OK : packedTree24.check model (((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true true).bisect 2 false false).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree20OK,packedTree23OK⟩

private def packedTree25 : ClippedChartTree 136 23 4 :=
  .split 0 false packedTree19 packedTree24

private theorem packedTree25OK : packedTree25.check model ((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true true).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree19OK,packedTree24OK⟩

private def packedTree26 : ClippedChartTree 136 23 4 :=
  .leaf (decodeClippedLeaf 16 187778215632223507023459735702399395557365880345518648873100666218337746598252413927579750863804398195880814491675159056918752353946387544107485677280264415552721791091848857492713638719487787780541835112565235442882210514997161739789067666931974 (-14819815591884389927341/3875000000000000000000:ℚ) true)

private theorem packedTree26OK : packedTree26.check model ((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true true).bisect 2 false true)=true := by
  decide +kernel

private def packedTree27 : ClippedChartTree 136 23 4 :=
  .split 2 false packedTree25 packedTree26

private theorem packedTree27OK : packedTree27.check model (((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree25OK,packedTree26OK⟩

private def packedTree28 : ClippedChartTree 136 23 4 :=
  .split 1 true packedTree18 packedTree27

private theorem packedTree28OK : packedTree28.check model ((tailRatioRanges (1:ℚ)).bisect 0 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree18OK,packedTree27OK⟩

private theorem tree_checked : tree.check model ((tailRatioRanges (1:ℚ)).bisect 0 true true)=true := by
  rw [show tree=packedTree28 from rfl]
  exact packedTree28OK

private theorem numeric310Collision196S3CompactSplitPartTdGrouped4Support16 (p : ℝ) (hL : (63/20 : ℝ)≤p) (hU : p≤(16/5 : ℝ)) (X : Matrix3)
    (chart : ChartFacts model.core.parameters p X model.core.orders model.core.signs)
    (mainPos : ∀ i,0<signedPair X model.core.signs i (model.core.orders i 0))
    (bank : ∀ j,(model.bank j).eval (chartPoint p X)≤(model.bank j).bound)
    (ranges : ((tailRatioRanges (1:ℚ)).bisect 0 true true).Contains X model.core.orders model.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(63/20 : ℝ) by norm_num).trans_le hL
  have hCore : ChartReplayFacts model.core p (63/20:ℚ) (16/5:ℚ) (16/11:ℚ) supportGrid310SharedP16D5N128 X := by
    refine ⟨chart,pPositive,by norm_num,by norm_num,(by simpa using hL),(by simpa using hU),by norm_num,by norm_num,
      by norm_num,by decide,supportGridValid310SharedP16D5N128,support_checked,(fun j => Fin.elim0 j),mainPos,?_⟩
    simp only [model,asRow,Row.eval]
    simp
  exact tree.sound ⟨hCore,cap_checked,bank⟩ ranges tree_checked


end HlawkaSchatten.MiddlePrimal
end


open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalConstruction HlawkaSchatten.MiddlePrimal HlawkaSchatten.LinearCertificate

theorem solution :
  (∀ (p : ℝ) (hL : (63/20 : ℝ)≤p) (hU : p≤(16/5 : ℝ)) (X : Matrix3)
    (chart : ChartFacts (⟨(74512619/65100000:ℚ),(256391473/108500000:ℚ),(877/1250:ℚ),(246134953621/1000000000000:ℚ),(42795567639/250000000000:ℚ)⟩ : ChartParameters) p X (![![0,1,2],![0,2,1],![1,0,2]] : Fin 3 → Fin 3 → Fin 3) (![![true,true,true],![true,true,true],![true,true,false]] : Fin 3 → Fin 3 → Bool))
    (mainPos : ∀ i,0<signedPair X (![![true,true,true],![true,true,true],![true,true,false]] : Fin 3 → Fin 3 → Bool) i ((![![0,1,2],![0,2,1],![1,0,2]] : Fin 3 → Fin 3 → Fin 3) i 0))
    (bank : ∀ j,((![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 4 → HlawkaSchatten.LinearCertificate.Row 16) j).eval (chartPoint p X)≤((![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 4 → HlawkaSchatten.LinearCertificate.Row 16) j).bound)
    (ranges : ((tailRatioRanges (1:ℚ)).bisect 0 true true).Contains X (![![0,1,2],![0,2,1],![1,0,2]] : Fin 3 → Fin 3 → Fin 3) (![![true,true,true],![true,true,true],![true,true,false]] : Fin 3 → Fin 3 → Bool)),
False) :=
  @HlawkaSchatten.MiddlePrimal.numeric310Collision196S3CompactSplitPartTdGrouped4Support16

#print axioms solution
