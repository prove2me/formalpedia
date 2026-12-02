-- Prove2me | solution 1 for Hlawka310.collision_cases_Split90S0Tgjfl
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-12-02T17:27:25.892676+00:00
-- url     : https://prove2.me/submissions/f4fe6d7a-1bee-458b-a69d-6a0448ffb053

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

private def gridExponents310SharedP63D20N64 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10229753962435, 10229753962438), (10461157906628, 10461157906631), (10694198412365, 10694198412368),
  (10928862367981, 10928862367984), (11165136958817, 11165136958820), (11403009656264, 11403009656267), (11642468207377, 11642468207380),
  (11883500624990, 11883500624993), (12126095178334, 12126095178337), (12370240384102, 12370240384105), (12615924997943, 12615924997946),
  (12863138006361, 12863138006364), (13111868618990, 13111868618993), (13362106261225, 13362106261228), (13613840567188, 13613840567191),
  (13867061373011, 13867061373014), (14121758710415, 14121758710418), (14377922800571, 14377922800574), (14635544048226, 14635544048229),
  (14894613036080, 14894613036083), (15155120519401, 15155120519404), (15417057420863, 15417057420866), (15680414825598, 15680414825601),
  (15945183976452, 15945183976455), (16211356269424, 16211356269427), (16478923249297, 16478923249300), (16747876605434, 16747876605437),
  (17018208167742, 17018208167745), (17289909902786, 17289909902789), (17562973910056, 17562973910059), (17837392418375, 17837392418378),
  (18113157782437, 18113157782440), (18390262479476, 18390262479479), (18668699106056, 18668699106059), (18948460374977, 18948460374980),
  (19229539112288, 19229539112291), (19511928254415, 19511928254418), (19795620845381, 19795620845384), (20080610034126, 20080610034129),
  (20366889071920, 20366889071923), (20654451309860, 20654451309863), (20943290196458, 20943290196461), (21233399275306, 21233399275309),
  (21524772182815, 21524772182818), (21817402646036, 21817402646039), (22111284480544, 22111284480547), (22406411588394, 22406411588397),
  (22702777956146, 22702777956149), (23000377652941, 23000377652944), (23299204828651, 23299204828654), (23599253712079, 23599253712082),
  (23900518609210, 23900518609213), (24202993901529, 24202993901532), (24506674044376, 24506674044379), (24811553565359, 24811553565362),
  (25117627062811, 25117627062814), (25424889204293, 25424889204296), (25733334725138, 25733334725141), (26042958427047, 26042958427050),
  (26353755176711, 26353755176714), (26665719904484, 26665719904487), (26978847603089, 26978847603092), (27293133326361, 27293133326364),
  (27608572188023, 27608572188026)
]

private def supportGrid310SharedP63D20N64 : PowerGrid 64 := ⟨fun i => gridExponents310SharedP63D20N64[i.val]!⟩

private theorem supportGridValid310SharedP63D20N64 : supportGrid310SharedP63D20N64.Valid (63/43:ℚ) (63/43:ℚ) := by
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

private def supportWords : Array ℕ := #[456368201252087642469225088842456306391697771421438185769364203131722469207270418404877529769133345017212796760619643797048630518560074641939649682432088687507656522795523710404397877448211350018260710771248953120832036587884983520048684546291673412924319871242189851282458556492096568744509817119473318845233040112463399142124854343231555571163686144656197285333648195125262194540879408759024362307635560291737527,
  323655997423939312759536094483479308112180485479221731847480379917354796174263892896208145565398237204212596076226578754418086952767204452493387708777082386599769319170110323651565626268418566081877154642400955208645442435190764692684252222252746224179617248086296059558368253882547470150080563155661520844323853936453235255528399080246219745340052759779553226811431765318220899719935148640648589849583451753735622,
  558000871029458316377351016252141064493869365713567844820720422032197832870295054507383341670899390735367346896585183694499560282200515526046812759248808118664531486235584871123234728840270746382049756150965439971872729851944428001038135476146613613811214533104774519457092072060189160368040314242173019696274246201195221888513084160575988620918757855743802899898087806703609515625202171437813272263226362972111042,
  487045776673540254959105877013293976951635173641343220426082419915574063117213828930745608114166356505467366125775974024443855781186871528635440978161784224360016380995423500939492766690422203752965435339056180075097244914508850042765771703812498766245761743166441210003527569619386688396107772979965754858802150126390674941390597065937316134486169391976110666184587718222825053202782010320374386256223167360447871,
  533165745939081318850125382859966879252397400692622323883205285575752195922031010690409904354680379514520900440983286632893282917176847415069080614530156608603032429401152371321503979764593413200158803970783208595212239353093947218871159115920994719403242346321966396193177080893179182243431457532635989466848664257703546889869027396505947190707117103115120514519201072184411980977668174047405590321945976482390217,
  774190251570154866399777714949299454739171329442731086483322615538283845906212404724820292481947496407443617419797278606512172017606839328961639552332065140722266081632588868482023247264759226132305688331023751832319302406722805119426817424130784941567727030582634917484166188789537656768555201185418611795577989409922413316476569264499193101967341974585675670547828019847394526436681087961043174328666679467491539,
  728751637976766606705989142337675711372413635300981023872616919140663529835483430459523868077959167759731594239861089206931986934434717554849219981242656686874677920253605928535825747055870446624800544579959334195306890863380668702926399249035058735226835938692192707622720662442785246459500203012880563601988480165876155365978558397918275947467238560340584336574525413236138699887546333173850448935749201742456048,
  819757072505322399493205699117807116944685682693168128721543666182924542237128947782674921806882452019410384705005495337670267362758170575439714893157233876145618833391006854752192873726616800877020236318135509838547555395554468200556156238862999059659775715470571643881639087692379206876711345371661087423371708073917481077885625065293301261843139822557710403739751943204498502808411397739082480673243535336276412,
  8339968491750613660789622851029370042918003809668748564817988279859316902771257759144878958191699740259974768491985642501608014320795298797955612809024810126001537502394434623505712]

private def model : ClippedChartReplay 64 135 19 4 where
  core := ⟨⟨(112769/100000:ℚ),(1204569/500000:ℚ),(877/1250:ℚ),(2505655196147/10000000000000:ℚ),(1747469418119/10000000000000:ℚ)⟩,![![0,1,2],![0,1,2],![1,0,2]],![![true,true,true],![true,false,false],![true,false,false]],
    (fun j => decodeChartSupport supportGrid310SharedP63D20N64 (by decide) (63/43:ℚ) supportWords[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(181130182647/2500000000000:ℚ),(337456049689/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(4380352287883/5000000000000:ℚ),(32149048367/100000000000:ℚ),(17327785521/1250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(1893529030137/2500000000000:ℚ),(1018341926331/2500000000000:ℚ),(544458220887/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(7199695345519/10000000000000:ℚ),(1326489962657/2500000000000:ℚ),(27373540843/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(8218865534443/10000000000000:ℚ),(535848707713/1250000000000:ℚ),(40552199863/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(3/4:ℚ),(1:ℚ)⟩,⟨(2881404785607/5000000000000:ℚ),(115031263503/250000000000:ℚ),(972266125733/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(4332095290029/5000000000000:ℚ),(381146319203/1250000000000:ℚ),(255470279057/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(723209234931/1000000000000:ℚ),(79649450891/156250000000:ℚ),(6355360333/78125000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(3919028768973/5000000000000:ℚ),(381146319203/1250000000000:ℚ),(668536800113/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(1575440452599/2500000000000:ℚ),(79649450891/156250000000:ℚ),(668536800113/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(4249228148491/5000000000000:ℚ),(32149048367/100000000000:ℚ),(148451924913/1250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8218865534443/10000000000000:ℚ),(535848707713/1250000000000:ℚ),(337456049689/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8432287490823/10000000000000:ℚ),(1018341926331/2500000000000:ℚ),(230745071499/5000000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(880779160719/1250000000000:ℚ),(115031263503/250000000000:ℚ),(544458220887/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(825628950101/1000000000000:ℚ),(1018341926331/2500000000000:ℚ),(6355360333/78125000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(1337464551873/1250000000000:ℚ),(0:ℚ),(0:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3573154107851/5000000000000:ℚ),(1018341926331/2500000000000:ℚ),(75836217331/250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3573154107851/5000000000000:ℚ),(1018341926331/2500000000000:ℚ),(75836217331/250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(8245222852483/10000000000000:ℚ),(266277021479/625000000000:ℚ),(27373540843/2500000000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩]]
  bank := ![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)]

private def tree : ClippedChartTree 135 19 4 :=
  .split 0 true
  (.split 0 false
  (.split 1 true
  (.split 2 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 560226986076748730967427471538314071724623138969176976999287433245085808446953464842117459804007514078940260149654222817517901010412815612422648482221567872381031801654448215606062187519884850833771641164694371763373668028521828050861558513123584 (-234783113448165338937/62500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2763179651667942647797269884501185145530283173907534457574231551179091531116718644893045894255810722053159334971749283373308957187102866919206490111222305943912630938122178449055706229450233161290601520866042316505288976973459479680529647083094272 (-373906044401069127849/100000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2536024441257388137197888100499122480262029992061626589881327469108047569536219706075625740516083767553491268421330069077249785654127028067066908863129635359469601012542640438838518229736087184270194535881828629640738003234483880332481299145347328 (-92822355627217685739/25000000000000000000:ℚ) true)))
  (.split 2 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 551245092494865525458606153853730248023216376571231422181298740711579989241957932950201970443271896782189805141825094038196890235348294689469597101775008210720646705320224667848915336430841286762991343527524937356976829484126592056189891826774272 (-1882983192366577841553/500000000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 822575429678484157406974533758718030084919205691641513245860830249644218209221541458542675592814559998934893793244483962037835528241732723956826672084458797322276023464814284580113913014146890097153619905083591118057870764535117480159192064413952 (-1874320578253819362207/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1531329415085011912737249390480765903387747553168345552231746848405859554795455424231991312959127563429680234544949813924478374267750285412847221791184729438806400909457255412571245366386552813849876345915028792150890197615825032848811661182931200 (-932194227494718762909/250000000000000000000:ℚ) true))))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 864479003566034971357222926699121438284810147291954401277578862193831908227709047736056926398883789983788286558405383909408651464925859603945983695223740541746066370588243185321556059100883715667021261376178156869319340680130600825374849318965504 (-1877441710477319381763/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1752208851802314507731755240617006329821580763132453654228228078018107108258516989201131135125299015939584448520684555038641158746716688313659816985233697538159586474453694378191188836409476553931040239509849220665574892385137459425646499190612224 (-463018625724002299989/125000000000000000000:ℚ) true)))))
  (.split 1 true
  (.split 2 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1559968537074230809555953833379691747960864246896243818989243497422062870624733388317255396593896839770494898467646625499213282844919235024176997961507198014266690544267800425061210412862314845981863076566266740390521780380869778392324568451199243 (-374226235096457237787/100000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3231134939820164680608385703673712343392797489974685922595330176236202429658200379014664595110348479792673587387240598463706795246906734375774085397511125503698014910346930876809111812880210268867365980879086506567419982962716626722931680650473603 (-1860757599650592543/500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3033074438275570058416773534524552778138736214476421753187141497155868093293382030083204704390277559928736249589517367321608964556279971481936623665836729467087283764690480252195596830962172108560996195122319424928113847849739535260036857711657091 (-183443575667245996857/50000000000000000000:ℚ) true)))
  (.split 2 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1316019541610497694115688965240291782102786308392709391524589947797418928470477621407223379748815444596174364148694783453514066760420300805970129234566489663266173737453127654011404966190374885591263771132436782787198218204568378075895940756492555 (-941385652093175331741/250000000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2836784528985286832951134197724899480885119977892369109422866623068378649397072264058147861861117113856726679496858339764398322090700865252057178182329006743499833225161719954070095369551972949398826567333215511413069593249757197431241354882355328 (-465418371293284131303/125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1253582260074727063148230102390949436327039951670774546197238528351951874678932061463315683135052208587010462037396750911497216726148704770483453821954114111674178317520891789173846964060683578395599038014503776360870137999371135370869077489901699 (-467017695816602537133/125000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 2107209121526532996251766907440081100981693218235200705883728619955211221544780833787872982053765436607540483352112092324562234638014699932981861562022492730340662761445751127447285991486656565943934098799606336265111338759109910531672449052238091 (-235158209750754041661/62500000000000000000:ℚ) true)))))
  (.split 1 true
  (.split 2 true
  (.split 0 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2482255396155841556468506426460448125278404478281229012185593687238757225874850595040612706135389010712030660511838417387883282628256278975940808487339506093736058450443529923602268940306532921062936663396772121811821896613079708618694765420302466 (-29101838605952397879/7812500000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3216152875125945192048680876524005359053544166506976736558903074266168057307511617214629856140053135309141681232368510120164046909594229746389505728368465638224632511508873358503582113482711544882194540225079905734449141952083023597666060927971458 (-464300857125905433/125000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1515610404561301855998789946421775651771320306523295388448621366551450620182273916990327691626142940935905928738927506197227708150127671919069207241632949423100427165975172041115100678135353010889665862117112413451423533480919211505655532468576528 (-467431344200072243817/125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3238454987086241171483519361327833134593236862896010464812389419575623109149093009981025575213389223953713231578715157512663026514028086669708627525522273993624608566079334474471400920946708243024466236860562595218459708193693787135008137457598736 (-466243271030071152567/125000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3218146298878199618330085101180885812391608113497309310870517154565397919147157253142316887714161218469328067099857257807097482954759681886696875377759427302875772923168072156813536104010295982317621346932440590819451365242549855295441022083825937 (-926638820295676973199/250000000000000000000:ℚ) true)))
  (.split 2 true
  (.split 0 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2401412571500125978536002133351028241266968342504325706473774176619616444858557199922045605438668498901662804299845341873569258639400128948925285182797809980763067246672526438300189041441941677270866128419952650061285465906150659132408007869079682 (-23457653569542955449/6250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2870073132413281875889001396874159188585454409591009668842051520606490755768562385819232016422232396716088123731833916973132607651431741565906116051785267264066159696915546411186167648977542249775671513694768627169145686238835027165823104385605762 (-469432365910643930781/125000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2441310948422438630070586215835769129879701040604201055343495531860212418319137749100758427296664892198606674245786299881136008116722402500870196798830503848320356283217981732688920270691760147419742875002754306867120890510241166298491337527910530 (-940217492726066353281/250000000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2312530778225357448948186186091055728447163329425264320385601613306543794998246342800106555098216687656834805304721702166582945296747778717871077620532304691598441924134449749473178334269668716373340667289677310826200180045221072276454833028268304 (-11600304642773311917/3125000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1414662500560129833300259921413344797346863754825295997208868352451888187794597486834139661691393399556115468115819703331902184226829752107191440420701644988787857779803534010991166843333612074447856985716530397202951591177052675075298425652764944 (-467336267759616667293/125000000000000000000:ℚ) true)))))
  (.leaf (decodeClippedLeaf 16 2054228256568497339318991795376582979910668371283365355846602278420676822917118710791656268769701865690027351131342501611327917199458339810119640469396072011362605934305361206433852331735123584998189475332359537082244687166867638603956631355363601 (-187927550274255249747/50000000000000000000:ℚ) true))))

private theorem cap_checked : ∀ j,ClippedCapPowers.Valid (model.capPower j) (model.caps j) (31/10:ℚ) := by
  decide +kernel

private def supportIndex {n : ℕ} (start : ℕ) (bound : start+n≤135) (j : Fin n) :
    Fin 135 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le bound⟩

private theorem supportThrough64 : ∀ j : Fin 64,((model.core.support (supportIndex 0 (by decide) j)).witness).Valid supportGrid310SharedP63D20N64 (63/43:ℚ) := by
  decide +kernel

private theorem supportThrough128 : ∀ j : Fin 64,((model.core.support (supportIndex 64 (by decide) j)).witness).Valid supportGrid310SharedP63D20N64 (63/43:ℚ) := by
  decide +kernel

private theorem supportThrough135 : ∀ j : Fin 7,((model.core.support (supportIndex 128 (by decide) j)).witness).Valid supportGrid310SharedP63D20N64 (63/43:ℚ) := by
  decide +kernel

private theorem support_checked : ∀ j,((model.core.support j).witness).Valid supportGrid310SharedP63D20N64 (63/43:ℚ) := by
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
  by_cases h135 : j.val<135
  · let offset : Fin 7 := ⟨j.val-128,by omega⟩
    have atIndex : supportIndex 128 (by decide) offset=j := by
      apply Fin.ext
      change 128+(j.val-128)=j.val
      omega
    have valid := supportThrough135 offset
    rwa [atIndex] at valid
  omega

private def packedTree0 : ClippedChartTree 135 19 4 :=
  .split 2 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 560226986076748730967427471538314071724623138969176976999287433245085808446953464842117459804007514078940260149654222817517901010412815612422648482221567872381031801654448215606062187519884850833771641164694371763373668028521828050861558513123584 (-234783113448165338937/62500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2763179651667942647797269884501185145530283173907534457574231551179091531116718644893045894255810722053159334971749283373308957187102866919206490111222305943912630938122178449055706229450233161290601520866042316505288976973459479680529647083094272 (-373906044401069127849/100000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2536024441257388137197888100499122480262029992061626589881327469108047569536219706075625740516083767553491268421330069077249785654127028067066908863129635359469601012542640438838518229736087184270194535881828629640738003234483880332481299145347328 (-92822355627217685739/25000000000000000000:ℚ) true))

private theorem packedTree0OK : packedTree0.check model ((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false true).bisect 1 false true).bisect 2 true true).bisect 0 true false).bisect 0 false false).bisect 1 true false)=true := by
  decide +kernel

private def packedTree1 : ClippedChartTree 135 19 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 551245092494865525458606153853730248023216376571231422181298740711579989241957932950201970443271896782189805141825094038196890235348294689469597101775008210720646705320224667848915336430841286762991343527524937356976829484126592056189891826774272 (-1882983192366577841553/500000000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 822575429678484157406974533758718030084919205691641513245860830249644218209221541458542675592814559998934893793244483962037835528241732723956826672084458797322276023464814284580113913014146890097153619905083591118057870764535117480159192064413952 (-1874320578253819362207/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1531329415085011912737249390480765903387747553168345552231746848405859554795455424231991312959127563429680234544949813924478374267750285412847221791184729438806400909457255412571245366386552813849876345915028792150890197615825032848811661182931200 (-932194227494718762909/250000000000000000000:ℚ) true)))

private theorem packedTree1OK : packedTree1.check model (((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false true).bisect 1 false true).bisect 2 true true).bisect 0 true false).bisect 0 false false).bisect 1 true true).bisect 2 true false)=true := by
  decide +kernel

private def packedTree2 : ClippedChartTree 135 19 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 864479003566034971357222926699121438284810147291954401277578862193831908227709047736056926398883789983788286558405383909408651464925859603945983695223740541746066370588243185321556059100883715667021261376178156869319340680130600825374849318965504 (-1877441710477319381763/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1752208851802314507731755240617006329821580763132453654228228078018107108258516989201131135125299015939584448520684555038641158746716688313659816985233697538159586474453694378191188836409476553931040239509849220665574892385137459425646499190612224 (-463018625724002299989/125000000000000000000:ℚ) true))

private theorem packedTree2OK : packedTree2.check model (((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false true).bisect 1 false true).bisect 2 true true).bisect 0 true false).bisect 0 false false).bisect 1 true true).bisect 2 true true)=true := by
  decide +kernel

private def packedTree3 : ClippedChartTree 135 19 4 :=
  .split 2 true packedTree1 packedTree2

private theorem packedTree3OK : packedTree3.check model ((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false true).bisect 1 false true).bisect 2 true true).bisect 0 true false).bisect 0 false false).bisect 1 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree1OK,packedTree2OK⟩

private def packedTree4 : ClippedChartTree 135 19 4 :=
  .split 1 true packedTree0 packedTree3

private theorem packedTree4OK : packedTree4.check model (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false true).bisect 1 false true).bisect 2 true true).bisect 0 true false).bisect 0 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree0OK,packedTree3OK⟩

private def packedTree5 : ClippedChartTree 135 19 4 :=
  .split 2 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1559968537074230809555953833379691747960864246896243818989243497422062870624733388317255396593896839770494898467646625499213282844919235024176997961507198014266690544267800425061210412862314845981863076566266740390521780380869778392324568451199243 (-374226235096457237787/100000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3231134939820164680608385703673712343392797489974685922595330176236202429658200379014664595110348479792673587387240598463706795246906734375774085397511125503698014910346930876809111812880210268867365980879086506567419982962716626722931680650473603 (-1860757599650592543/500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3033074438275570058416773534524552778138736214476421753187141497155868093293382030083204704390277559928736249589517367321608964556279971481936623665836729467087283764690480252195596830962172108560996195122319424928113847849739535260036857711657091 (-183443575667245996857/50000000000000000000:ℚ) true))

private theorem packedTree5OK : packedTree5.check model ((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false true).bisect 1 false true).bisect 2 true true).bisect 0 true false).bisect 0 false true).bisect 1 true false)=true := by
  decide +kernel

private def packedTree6 : ClippedChartTree 135 19 4 :=
  .split 2 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1316019541610497694115688965240291782102786308392709391524589947797418928470477621407223379748815444596174364148694783453514066760420300805970129234566489663266173737453127654011404966190374885591263771132436782787198218204568378075895940756492555 (-941385652093175331741/250000000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2836784528985286832951134197724899480885119977892369109422866623068378649397072264058147861861117113856726679496858339764398322090700865252057178182329006743499833225161719954070095369551972949398826567333215511413069593249757197431241354882355328 (-465418371293284131303/125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1253582260074727063148230102390949436327039951670774546197238528351951874678932061463315683135052208587010462037396750911497216726148704770483453821954114111674178317520891789173846964060683578395599038014503776360870137999371135370869077489901699 (-467017695816602537133/125000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 2107209121526532996251766907440081100981693218235200705883728619955211221544780833787872982053765436607540483352112092324562234638014699932981861562022492730340662761445751127447285991486656565943934098799606336265111338759109910531672449052238091 (-235158209750754041661/62500000000000000000:ℚ) true))

private theorem packedTree6OK : packedTree6.check model ((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false true).bisect 1 false true).bisect 2 true true).bisect 0 true false).bisect 0 false true).bisect 1 true true)=true := by
  decide +kernel

private def packedTree7 : ClippedChartTree 135 19 4 :=
  .split 1 true packedTree5 packedTree6

private theorem packedTree7OK : packedTree7.check model (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false true).bisect 1 false true).bisect 2 true true).bisect 0 true false).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree5OK,packedTree6OK⟩

private def packedTree8 : ClippedChartTree 135 19 4 :=
  .split 0 false packedTree4 packedTree7

private theorem packedTree8OK : packedTree8.check model ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false true).bisect 1 false true).bisect 2 true true).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree4OK,packedTree7OK⟩

private def packedTree9 : ClippedChartTree 135 19 4 :=
  .split 0 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2482255396155841556468506426460448125278404478281229012185593687238757225874850595040612706135389010712030660511838417387883282628256278975940808487339506093736058450443529923602268940306532921062936663396772121811821896613079708618694765420302466 (-29101838605952397879/7812500000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3216152875125945192048680876524005359053544166506976736558903074266168057307511617214629856140053135309141681232368510120164046909594229746389505728368465638224632511508873358503582113482711544882194540225079905734449141952083023597666060927971458 (-464300857125905433/125000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1515610404561301855998789946421775651771320306523295388448621366551450620182273916990327691626142940935905928738927506197227708150127671919069207241632949423100427165975172041115100678135353010889665862117112413451423533480919211505655532468576528 (-467431344200072243817/125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3238454987086241171483519361327833134593236862896010464812389419575623109149093009981025575213389223953713231578715157512663026514028086669708627525522273993624608566079334474471400920946708243024466236860562595218459708193693787135008137457598736 (-466243271030071152567/125000000000000000000:ℚ) true)))

private theorem packedTree9OK : packedTree9.check model ((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false true).bisect 1 false true).bisect 2 true true).bisect 0 true true).bisect 1 true false).bisect 2 true false)=true := by
  decide +kernel

private def packedTree10 : ClippedChartTree 135 19 4 :=
  .leaf (decodeClippedLeaf 16 3218146298878199618330085101180885812391608113497309310870517154565397919147157253142316887714161218469328067099857257807097482954759681886696875377759427302875772923168072156813536104010295982317621346932440590819451365242549855295441022083825937 (-926638820295676973199/250000000000000000000:ℚ) true)

private theorem packedTree10OK : packedTree10.check model ((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false true).bisect 1 false true).bisect 2 true true).bisect 0 true true).bisect 1 true false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree11 : ClippedChartTree 135 19 4 :=
  .split 2 true packedTree9 packedTree10

private theorem packedTree11OK : packedTree11.check model (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false true).bisect 1 false true).bisect 2 true true).bisect 0 true true).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree9OK,packedTree10OK⟩

private def packedTree12 : ClippedChartTree 135 19 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 2401412571500125978536002133351028241266968342504325706473774176619616444858557199922045605438668498901662804299845341873569258639400128948925285182797809980763067246672526438300189041441941677270866128419952650061285465906150659132408007869079682 (-23457653569542955449/6250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2870073132413281875889001396874159188585454409591009668842051520606490755768562385819232016422232396716088123731833916973132607651431741565906116051785267264066159696915546411186167648977542249775671513694768627169145686238835027165823104385605762 (-469432365910643930781/125000000000000000000:ℚ) true))

private theorem packedTree12OK : packedTree12.check model (((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false true).bisect 1 false true).bisect 2 true true).bisect 0 true true).bisect 1 true true).bisect 2 true false).bisect 0 false false)=true := by
  decide +kernel

private def packedTree13 : ClippedChartTree 135 19 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 2441310948422438630070586215835769129879701040604201055343495531860212418319137749100758427296664892198606674245786299881136008116722402500870196798830503848320356283217981732688920270691760147419742875002754306867120890510241166298491337527910530 (-940217492726066353281/250000000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2312530778225357448948186186091055728447163329425264320385601613306543794998246342800106555098216687656834805304721702166582945296747778717871077620532304691598441924134449749473178334269668716373340667289677310826200180045221072276454833028268304 (-11600304642773311917/3125000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1414662500560129833300259921413344797346863754825295997208868352451888187794597486834139661691393399556115468115819703331902184226829752107191440420701644988787857779803534010991166843333612074447856985716530397202951591177052675075298425652764944 (-467336267759616667293/125000000000000000000:ℚ) true)))

private theorem packedTree13OK : packedTree13.check model (((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false true).bisect 1 false true).bisect 2 true true).bisect 0 true true).bisect 1 true true).bisect 2 true false).bisect 0 false true)=true := by
  decide +kernel

private def packedTree14 : ClippedChartTree 135 19 4 :=
  .split 0 false packedTree12 packedTree13

private theorem packedTree14OK : packedTree14.check model ((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false true).bisect 1 false true).bisect 2 true true).bisect 0 true true).bisect 1 true true).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree12OK,packedTree13OK⟩

private def packedTree15 : ClippedChartTree 135 19 4 :=
  .leaf (decodeClippedLeaf 16 2054228256568497339318991795376582979910668371283365355846602278420676822917118710791656268769701865690027351131342501611327917199458339810119640469396072011362605934305361206433852331735123584998189475332359537082244687166867638603956631355363601 (-187927550274255249747/50000000000000000000:ℚ) true)

private theorem packedTree15OK : packedTree15.check model ((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false true).bisect 1 false true).bisect 2 true true).bisect 0 true true).bisect 1 true true).bisect 2 true true)=true := by
  decide +kernel

private def packedTree16 : ClippedChartTree 135 19 4 :=
  .split 2 true packedTree14 packedTree15

private theorem packedTree16OK : packedTree16.check model (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false true).bisect 1 false true).bisect 2 true true).bisect 0 true true).bisect 1 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree14OK,packedTree15OK⟩

private def packedTree17 : ClippedChartTree 135 19 4 :=
  .split 1 true packedTree11 packedTree16

private theorem packedTree17OK : packedTree17.check model ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false true).bisect 1 false true).bisect 2 true true).bisect 0 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree11OK,packedTree16OK⟩

private def packedTree18 : ClippedChartTree 135 19 4 :=
  .split 0 true packedTree8 packedTree17

private theorem packedTree18OK : packedTree18.check model (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false true).bisect 1 false true).bisect 2 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree8OK,packedTree17OK⟩

private theorem tree_checked : tree.check model (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false true).bisect 1 false true).bisect 2 true true)=true := by
  rw [show tree=packedTree18 from rfl]
  exact packedTree18OK

private theorem numeric310Collision90S0CompactSplitPartTgjflGrouped4Support16 (p : ℝ) (hL : (31/10 : ℝ)≤p) (hU : p≤(63/20 : ℝ)) (X : Matrix3)
    (chart : ChartFacts model.core.parameters p X model.core.orders model.core.signs)
    (mainPos : ∀ i,0<signedPair X model.core.signs i (model.core.orders i 0))
    (bank : ∀ j,(model.bank j).eval (chartPoint p X)≤(model.bank j).bound)
    (ranges : (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false true).bisect 1 false true).bisect 2 true true).Contains X model.core.orders model.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(31/10 : ℝ) by norm_num).trans_le hL
  have hCore : ChartReplayFacts model.core p (31/10:ℚ) (63/20:ℚ) (63/43:ℚ) supportGrid310SharedP63D20N64 X := by
    refine ⟨chart,pPositive,by norm_num,by norm_num,(by simpa using hL),(by simpa using hU),by norm_num,by norm_num,
      by norm_num,by decide,supportGridValid310SharedP63D20N64,support_checked,(fun j => Fin.elim0 j),mainPos,?_⟩
    simp only [model,asRow,Row.eval]
    simp
  exact tree.sound ⟨hCore,cap_checked,bank⟩ ranges tree_checked


end HlawkaSchatten.MiddlePrimal
end


open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalConstruction HlawkaSchatten.MiddlePrimal HlawkaSchatten.LinearCertificate

theorem solution :
  (∀ (p : ℝ) (hL : (31/10 : ℝ)≤p) (hU : p≤(63/20 : ℝ)) (X : Matrix3)
    (chart : ChartFacts (⟨(112769/100000:ℚ),(1204569/500000:ℚ),(877/1250:ℚ),(2505655196147/10000000000000:ℚ),(1747469418119/10000000000000:ℚ)⟩ : ChartParameters) p X (![![0,1,2],![0,1,2],![1,0,2]] : Fin 3 → Fin 3 → Fin 3) (![![true,true,true],![true,false,false],![true,false,false]] : Fin 3 → Fin 3 → Bool))
    (mainPos : ∀ i,0<signedPair X (![![true,true,true],![true,false,false],![true,false,false]] : Fin 3 → Fin 3 → Bool) i ((![![0,1,2],![0,1,2],![1,0,2]] : Fin 3 → Fin 3 → Fin 3) i 0))
    (bank : ∀ j,((![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 4 → HlawkaSchatten.LinearCertificate.Row 16) j).eval (chartPoint p X)≤((![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 4 → HlawkaSchatten.LinearCertificate.Row 16) j).bound)
    (ranges : (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false true).bisect 1 false true).bisect 2 true true).Contains X (![![0,1,2],![0,1,2],![1,0,2]] : Fin 3 → Fin 3 → Fin 3) (![![true,true,true],![true,false,false],![true,false,false]] : Fin 3 → Fin 3 → Bool)),
False) :=
  @HlawkaSchatten.MiddlePrimal.numeric310Collision90S0CompactSplitPartTgjflGrouped4Support16

#print axioms solution
