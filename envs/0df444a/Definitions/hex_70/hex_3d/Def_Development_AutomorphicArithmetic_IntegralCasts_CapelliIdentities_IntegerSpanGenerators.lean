-- Prove2me | Definitions.hex_70.hex_3d.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_IntegerSpanGenerators
-- name    : Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_IntegerSpanGenerators
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-29T09:23:52.37113+00:00
-- url     : https://prove2.me/theorems/703da7d1-a8d7-4329-a21b-39ebfea3ed70
-- title:
--   Integer Span Generators
-- statement:
--   Definitions and structural lemmas for Integer Span Generators, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/IntegerSpanGenerators.lean

import Mathlib
import Definitions.hex_b9.hex_da.Def_Formalism_SharpRestriction_LevelLetterCocycles_CrystallineLiftingInputs
import Definitions.hex_9c.hex_86.Def_Formalism_WeaklyAdmissibleFiltrations_Statement
import Definitions.hex_b8.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataNLoc
import Definitions.hex_f9.hex_89.Def_Formalism_SharpRestriction_LevelLetterCocycles_BaseChangePreservesUnitaryOf
import Definitions.hex_f6.hex_33.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArcLiftingSetup
import Definitions.hex_5f.hex_fc.Def_Formalism_SharpRestriction_LevelLetterCocycles_LiftingTheory
import Definitions.hex_4b.hex_52.Def_Formalism_SharpRestriction_LevelLetterCocycles_DeltaInvariantLattices
import Definitions.hex_a5.hex_14.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_FiltrationExponentBound
import Definitions.hex_1b.hex_96.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_DivisibilityFiltration
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable def UpperTheory.Reformulated.B.IntegerSpanGenerators.Zspan :
    {G : Type} →
      [inst : Group G] →
        [inst_1 : TopologicalSpace G] →
          {Qp K₀ K : Type} →
            [inst_2 : Field Qp] →
              [inst_3 : Field K₀] →
                [inst_4 : Field K] →
                  [inst_5 :
                      @Algebra Qp K₀ (@Semifield.toCommSemiring Qp (@Field.toSemifield Qp inst_2))
                        (@DivisionSemiring.toSemiring K₀
                          (@Semifield.toDivisionSemiring K₀ (@Field.toSemifield K₀ inst_3)))] →
                    [inst_6 :
                        @Algebra Qp K (@Semifield.toCommSemiring Qp (@Field.toSemifield Qp inst_2))
                          (@DivisionSemiring.toSemiring K
                            (@Semifield.toDivisionSemiring K (@Field.toSemifield K inst_4)))] →
                      [inst_7 :
                          @Algebra K₀ K (@Semifield.toCommSemiring K₀ (@Field.toSemifield K₀ inst_3))
                            (@DivisionSemiring.toSemiring K
                              (@Semifield.toDivisionSemiring K (@Field.toSemifield K inst_4)))] →
                        [inst_8 :
                            @IsScalarTower Qp K₀ K
                              (@Algebra.toSMul Qp K₀ (@Semifield.toCommSemiring Qp (@Field.toSemifield Qp inst_2))
                                (@DivisionSemiring.toSemiring K₀
                                  (@Semifield.toDivisionSemiring K₀ (@Field.toSemifield K₀ inst_3)))
                                inst_5)
                              (@Algebra.toSMul K₀ K (@Semifield.toCommSemiring K₀ (@Field.toSemifield K₀ inst_3))
                                (@DivisionSemiring.toSemiring K
                                  (@Semifield.toDivisionSemiring K (@Field.toSemifield K inst_4)))
                                inst_7)
                              (@Algebra.toSMul Qp K (@Semifield.toCommSemiring Qp (@Field.toSemifield Qp inst_2))
                                (@DivisionSemiring.toSemiring K
                                  (@Semifield.toDivisionSemiring K (@Field.toSemifield K inst_4)))
                                inst_6)] →
                          {B BdR : Type} →
                            [inst_9 : CommRing B] →
                              [inst_10 : CommRing BdR] →
                                [inst_11 :
                                    @Algebra Qp B (@Semifield.toCommSemiring Qp (@Field.toSemifield Qp inst_2))
                                      (@CommSemiring.toSemiring B (@CommRing.toCommSemiring B inst_9))] →
                                  [inst_12 :
                                      @Algebra K₀ B (@Semifield.toCommSemiring K₀ (@Field.toSemifield K₀ inst_3))
                                        (@CommSemiring.toSemiring B (@CommRing.toCommSemiring B inst_9))] →
                                    [inst_13 :
                                        @IsScalarTower Qp K₀ B
                                          (@Algebra.toSMul Qp K₀
                                            (@Semifield.toCommSemiring Qp (@Field.toSemifield Qp inst_2))
                                            (@DivisionSemiring.toSemiring K₀
                                              (@Semifield.toDivisionSemiring K₀ (@Field.toSemifield K₀ inst_3)))
                                            inst_5)
                                          (@Algebra.toSMul K₀ B
                                            (@Semifield.toCommSemiring K₀ (@Field.toSemifield K₀ inst_3))
                                            (@CommSemiring.toSemiring B (@CommRing.toCommSemiring B inst_9)) inst_12)
                                          (@Algebra.toSMul Qp B
                                            (@Semifield.toCommSemiring Qp (@Field.toSemifield Qp inst_2))
                                            (@CommSemiring.toSemiring B (@CommRing.toCommSemiring B inst_9)) inst_11)] →
                                      [inst_14 :
                                          @Algebra Qp BdR (@Semifield.toCommSemiring Qp (@Field.toSemifield Qp inst_2))
                                            (@CommSemiring.toSemiring BdR (@CommRing.toCommSemiring BdR inst_10))] →
                                        [inst_15 :
                                            @Algebra K₀ BdR (@Semifield.toCommSemiring K₀ (@Field.toSemifield K₀ inst_3))
                                              (@CommSemiring.toSemiring BdR (@CommRing.toCommSemiring BdR inst_10))] →
                                          [inst_16 :
                                              @Algebra K BdR (@Semifield.toCommSemiring K (@Field.toSemifield K inst_4))
                                                (@CommSemiring.toSemiring BdR (@CommRing.toCommSemiring BdR inst_10))] →
                                            [inst_17 :
                                                @IsScalarTower Qp K BdR
                                                  (@Algebra.toSMul Qp K
                                                    (@Semifield.toCommSemiring Qp (@Field.toSemifield Qp inst_2))
                                                    (@DivisionSemiring.toSemiring K
                                                      (@Semifield.toDivisionSemiring K (@Field.toSemifield K inst_4)))
                                                    inst_6)
                                                  (@Algebra.toSMul K BdR
                                                    (@Semifield.toCommSemiring K (@Field.toSemifield K inst_4))
                                                    (@CommSemiring.toSemiring BdR (@CommRing.toCommSemiring BdR inst_10))
                                                    inst_16)
                                                  (@Algebra.toSMul Qp BdR
                                                    (@Semifield.toCommSemiring Qp (@Field.toSemifield Qp inst_2))
                                                    (@CommSemiring.toSemiring BdR (@CommRing.toCommSemiring BdR inst_10))
                                                    inst_14)] →
                                              [inst_18 :
                                                  @IsScalarTower K₀ K BdR
                                                    (@Algebra.toSMul K₀ K
                                                      (@Semifield.toCommSemiring K₀ (@Field.toSemifield K₀ inst_3))
                                                      (@DivisionSemiring.toSemiring K
                                                        (@Semifield.toDivisionSemiring K (@Field.toSemifield K inst_4)))
                                                      inst_7)
                                                    (@Algebra.toSMul K BdR
                                                      (@Semifield.toCommSemiring K (@Field.toSemifield K inst_4))
                                                      (@CommSemiring.toSemiring BdR (@CommRing.toCommSemiring BdR inst_10))
                                                      inst_16)
                                                    (@Algebra.toSMul K₀ BdR
                                                      (@Semifield.toCommSemiring K₀ (@Field.toSemifield K₀ inst_3))
                                                      (@CommSemiring.toSemiring BdR (@CommRing.toCommSemiring BdR inst_10))
                                                      inst_15)] →
                                                [inst_19 :
                                                    @IsScalarTower Qp K₀ BdR
                                                      (@Algebra.toSMul Qp K₀
                                                        (@Semifield.toCommSemiring Qp (@Field.toSemifield Qp inst_2))
                                                        (@DivisionSemiring.toSemiring K₀
                                                          (@Semifield.toDivisionSemiring K₀ (@Field.toSemifield K₀ inst_3)))
                                                        inst_5)
                                                      (@Algebra.toSMul K₀ BdR
                                                        (@Semifield.toCommSemiring K₀ (@Field.toSemifield K₀ inst_3))
                                                        (@CommSemiring.toSemiring BdR
                                                          (@CommRing.toCommSemiring BdR inst_10))
                                                        inst_15)
                                                      (@Algebra.toSMul Qp BdR
                                                        (@Semifield.toCommSemiring Qp (@Field.toSemifield Qp inst_2))
                                                        (@CommSemiring.toSemiring BdR
                                                          (@CommRing.toCommSemiring BdR inst_10))
                                                        inst_14)] →
                                                  {PD :
                                                      @Formalism.WeaklyAdmissibleFiltrations.PeriodData G inst Qp K₀ K inst_2 inst_3 inst_4 inst_5 inst_6
                                                        inst_7 inst_8 B BdR inst_9 inst_10 inst_11 inst_12 inst_13 inst_14
                                                        inst_15 inst_16 inst_17 inst_18 inst_19} →
                                                    {LL O : Type} →
                                                      [inst_20 : Field LL] →
                                                        [inst_21 :
                                                            @Algebra Qp LL
                                                              (@Semifield.toCommSemiring Qp (@Field.toSemifield Qp inst_2))
                                                              (@DivisionSemiring.toSemiring LL
                                                                (@Semifield.toDivisionSemiring LL
                                                                  (@Field.toSemifield LL inst_20)))] →
                                                          [inst_22 : TopologicalSpace LL] →
                                                            [inst_23 : CommRing O] →
                                                              [inst_24 :
                                                                  @Algebra O LL (@CommRing.toCommSemiring O inst_23)
                                                                    (@DivisionSemiring.toSemiring LL
                                                                      (@Semifield.toDivisionSemiring LL
                                                                        (@Field.toSemifield LL inst_20)))] →
                                                                {v :
                                                                    @AddValuation LL
                                                                      (@DivisionRing.toRing LL
                                                                        (@Field.toDivisionRing LL inst_20))
                                                                      (WithTop Rat)
                                                                      (@WithTop.linearOrderedAddCommMonoidWithTop Rat
                                                                        (@AddCommGroup.toAddCancelCommMonoid Rat
                                                                          Rat.addCommGroup)
                                                                        Rat.linearOrder Rat.instIsOrderedAddMonoid)} →
                                                                  {n : Nat} →
                                                                    (W :
                                                                        @Formalism.BasicNotions.LocWach G inst inst_1 Qp K₀ K inst_2
                                                                          inst_3 inst_4 inst_5 inst_6 inst_7 inst_8 B BdR
                                                                          inst_9 inst_10 inst_11 inst_12 inst_13 inst_14
                                                                          inst_15 inst_16 inst_17 inst_18 inst_19 PD LL O
                                                                          inst_20 inst_21 inst_23 inst_24 inst_22 v n) →
                                                                      (T :
                                                                          @Formalism.BasicNotions.LocLat G inst inst_1 Qp LL O inst_2
                                                                            inst_20 inst_21 inst_23 inst_24 inst_22) →
                                                                        ZMod n →
                                                                          Nat →
                                                                            Nat →
                                                                              Nat →
                                                                                Nat →
                                                                                  @Submodule (@Formalism.BasicNotions.LetA O inst_23 n)
                                                                                    (@Formalism.BasicNotions.LocWach.DD G inst inst_1 Qp
                                                                                      K₀ K inst_2 inst_3 inst_4 inst_5
                                                                                      inst_6 inst_7 inst_8 B BdR inst_9
                                                                                      inst_10 inst_11 inst_12 inst_13
                                                                                      inst_14 inst_15 inst_16 inst_17
                                                                                      inst_18 inst_19 PD LL O inst_20
                                                                                      inst_21 inst_23 inst_24 inst_22 v n W
                                                                                      T)
                                                                                    (@Pi.semiring (ZMod n)
                                                                                      (fun (a : ZMod n) ↦ PowerSeries O)
                                                                                      fun (i : ZMod n) ↦
                                                                                      @MvPowerSeries.instSemiring Unit O
                                                                                        (@CommSemiring.toSemiring O
                                                                                          (@CommRing.toCommSemiring O
                                                                                            inst_23)))
                                                                                    (@AddCommGroup.toAddCommMonoid
                                                                                      (@Formalism.BasicNotions.LocWach.DD G inst inst_1 Qp
                                                                                        K₀ K inst_2 inst_3 inst_4 inst_5
                                                                                        inst_6 inst_7 inst_8 B BdR inst_9
                                                                                        inst_10 inst_11 inst_12 inst_13
                                                                                        inst_14 inst_15 inst_16 inst_17
                                                                                        inst_18 inst_19 PD LL O inst_20
                                                                                        inst_21 inst_23 inst_24 inst_22 v n
                                                                                        W T)
                                                                                      (@Formalism.BasicNotions.LocWach.ddAcg G inst inst_1
                                                                                        Qp K₀ K inst_2 inst_3 inst_4 inst_5
                                                                                        inst_6 inst_7 inst_8 B BdR inst_9
                                                                                        inst_10 inst_11 inst_12 inst_13
                                                                                        inst_14 inst_15 inst_16 inst_17
                                                                                        inst_18 inst_19 PD LL O inst_20
                                                                                        inst_21 inst_23 inst_24 inst_22 v n
                                                                                        W T))
                                                                                    (@Formalism.BasicNotions.LocWach.ddModA G inst inst_1
                                                                                      Qp K₀ K inst_2 inst_3 inst_4 inst_5
                                                                                      inst_6 inst_7 inst_8 B BdR inst_9
                                                                                      inst_10 inst_11 inst_12 inst_13
                                                                                      inst_14 inst_15 inst_16 inst_17
                                                                                      inst_18 inst_19 PD LL O inst_20
                                                                                      inst_21 inst_23 inst_24 inst_22 v n W
                                                                                      T) :=
    fun {G : Type} [inst : Group G] [inst_1 : TopologicalSpace G] {Qp K₀ K : Type} [inst_2 : Field Qp] [inst_3 : Field K₀]
        [inst_4 : Field K]
        [inst_5 :
          @Algebra Qp K₀ (@Semifield.toCommSemiring Qp (@Field.toSemifield Qp inst_2))
            (@DivisionSemiring.toSemiring K₀ (@Semifield.toDivisionSemiring K₀ (@Field.toSemifield K₀ inst_3)))]
        [inst_6 :
          @Algebra Qp K (@Semifield.toCommSemiring Qp (@Field.toSemifield Qp inst_2))
            (@DivisionSemiring.toSemiring K (@Semifield.toDivisionSemiring K (@Field.toSemifield K inst_4)))]
        [inst_7 :
          @Algebra K₀ K (@Semifield.toCommSemiring K₀ (@Field.toSemifield K₀ inst_3))
            (@DivisionSemiring.toSemiring K (@Semifield.toDivisionSemiring K (@Field.toSemifield K inst_4)))]
        [inst_8 :
          @IsScalarTower Qp K₀ K
            (@Algebra.toSMul Qp K₀ (@Semifield.toCommSemiring Qp (@Field.toSemifield Qp inst_2))
              (@DivisionSemiring.toSemiring K₀ (@Semifield.toDivisionSemiring K₀ (@Field.toSemifield K₀ inst_3))) inst_5)
            (@Algebra.toSMul K₀ K (@Semifield.toCommSemiring K₀ (@Field.toSemifield K₀ inst_3))
              (@DivisionSemiring.toSemiring K (@Semifield.toDivisionSemiring K (@Field.toSemifield K inst_4))) inst_7)
            (@Algebra.toSMul Qp K (@Semifield.toCommSemiring Qp (@Field.toSemifield Qp inst_2))
              (@DivisionSemiring.toSemiring K (@Semifield.toDivisionSemiring K (@Field.toSemifield K inst_4))) inst_6)]
        {B BdR : Type} [inst_9 : CommRing B] [inst_10 : CommRing BdR]
        [inst_11 :
          @Algebra Qp B (@Semifield.toCommSemiring Qp (@Field.toSemifield Qp inst_2))
            (@CommSemiring.toSemiring B (@CommRing.toCommSemiring B inst_9))]
        [inst_12 :
          @Algebra K₀ B (@Semifield.toCommSemiring K₀ (@Field.toSemifield K₀ inst_3))
            (@CommSemiring.toSemiring B (@CommRing.toCommSemiring B inst_9))]
        [inst_13 :
          @IsScalarTower Qp K₀ B
            (@Algebra.toSMul Qp K₀ (@Semifield.toCommSemiring Qp (@Field.toSemifield Qp inst_2))
              (@DivisionSemiring.toSemiring K₀ (@Semifield.toDivisionSemiring K₀ (@Field.toSemifield K₀ inst_3))) inst_5)
            (@Algebra.toSMul K₀ B (@Semifield.toCommSemiring K₀ (@Field.toSemifield K₀ inst_3))
              (@CommSemiring.toSemiring B (@CommRing.toCommSemiring B inst_9)) inst_12)
            (@Algebra.toSMul Qp B (@Semifield.toCommSemiring Qp (@Field.toSemifield Qp inst_2))
              (@CommSemiring.toSemiring B (@CommRing.toCommSemiring B inst_9)) inst_11)]
        [inst_14 :
          @Algebra Qp BdR (@Semifield.toCommSemiring Qp (@Field.toSemifield Qp inst_2))
            (@CommSemiring.toSemiring BdR (@CommRing.toCommSemiring BdR inst_10))]
        [inst_15 :
          @Algebra K₀ BdR (@Semifield.toCommSemiring K₀ (@Field.toSemifield K₀ inst_3))
            (@CommSemiring.toSemiring BdR (@CommRing.toCommSemiring BdR inst_10))]
        [inst_16 :
          @Algebra K BdR (@Semifield.toCommSemiring K (@Field.toSemifield K inst_4))
            (@CommSemiring.toSemiring BdR (@CommRing.toCommSemiring BdR inst_10))]
        [inst_17 :
          @IsScalarTower Qp K BdR
            (@Algebra.toSMul Qp K (@Semifield.toCommSemiring Qp (@Field.toSemifield Qp inst_2))
              (@DivisionSemiring.toSemiring K (@Semifield.toDivisionSemiring K (@Field.toSemifield K inst_4))) inst_6)
            (@Algebra.toSMul K BdR (@Semifield.toCommSemiring K (@Field.toSemifield K inst_4))
              (@CommSemiring.toSemiring BdR (@CommRing.toCommSemiring BdR inst_10)) inst_16)
            (@Algebra.toSMul Qp BdR (@Semifield.toCommSemiring Qp (@Field.toSemifield Qp inst_2))
              (@CommSemiring.toSemiring BdR (@CommRing.toCommSemiring BdR inst_10)) inst_14)]
        [inst_18 :
          @IsScalarTower K₀ K BdR
            (@Algebra.toSMul K₀ K (@Semifield.toCommSemiring K₀ (@Field.toSemifield K₀ inst_3))
              (@DivisionSemiring.toSemiring K (@Semifield.toDivisionSemiring K (@Field.toSemifield K inst_4))) inst_7)
            (@Algebra.toSMul K BdR (@Semifield.toCommSemiring K (@Field.toSemifield K inst_4))
              (@CommSemiring.toSemiring BdR (@CommRing.toCommSemiring BdR inst_10)) inst_16)
            (@Algebra.toSMul K₀ BdR (@Semifield.toCommSemiring K₀ (@Field.toSemifield K₀ inst_3))
              (@CommSemiring.toSemiring BdR (@CommRing.toCommSemiring BdR inst_10)) inst_15)]
        [inst_19 :
          @IsScalarTower Qp K₀ BdR
            (@Algebra.toSMul Qp K₀ (@Semifield.toCommSemiring Qp (@Field.toSemifield Qp inst_2))
              (@DivisionSemiring.toSemiring K₀ (@Semifield.toDivisionSemiring K₀ (@Field.toSemifield K₀ inst_3))) inst_5)
            (@Algebra.toSMul K₀ BdR (@Semifield.toCommSemiring K₀ (@Field.toSemifield K₀ inst_3))
              (@CommSemiring.toSemiring BdR (@CommRing.toCommSemiring BdR inst_10)) inst_15)
            (@Algebra.toSMul Qp BdR (@Semifield.toCommSemiring Qp (@Field.toSemifield Qp inst_2))
              (@CommSemiring.toSemiring BdR (@CommRing.toCommSemiring BdR inst_10)) inst_14)]
        {PD :
          @Formalism.WeaklyAdmissibleFiltrations.PeriodData G inst Qp K₀ K inst_2 inst_3 inst_4 inst_5 inst_6 inst_7 inst_8 B BdR inst_9 inst_10 inst_11
            inst_12 inst_13 inst_14 inst_15 inst_16 inst_17 inst_18 inst_19}
        {LL O : Type} [inst_20 : Field LL]
        [inst_21 :
          @Algebra Qp LL (@Semifield.toCommSemiring Qp (@Field.toSemifield Qp inst_2))
            (@DivisionSemiring.toSemiring LL (@Semifield.toDivisionSemiring LL (@Field.toSemifield LL inst_20)))]
        [inst_22 : TopologicalSpace LL] [inst_23 : CommRing O]
        [inst_24 :
          @Algebra O LL (@CommRing.toCommSemiring O inst_23)
            (@DivisionSemiring.toSemiring LL (@Semifield.toDivisionSemiring LL (@Field.toSemifield LL inst_20)))]
        {v :
          @AddValuation LL (@DivisionRing.toRing LL (@Field.toDivisionRing LL inst_20)) (WithTop Rat)
            (@WithTop.linearOrderedAddCommMonoidWithTop Rat (@AddCommGroup.toAddCancelCommMonoid Rat Rat.addCommGroup)
              Rat.linearOrder Rat.instIsOrderedAddMonoid)}
        {n : Nat}
        (W :
          @Formalism.BasicNotions.LocWach G inst inst_1 Qp K₀ K inst_2 inst_3 inst_4 inst_5 inst_6 inst_7 inst_8 B BdR inst_9 inst_10
            inst_11 inst_12 inst_13 inst_14 inst_15 inst_16 inst_17 inst_18 inst_19 PD LL O inst_20 inst_21 inst_23 inst_24
            inst_22 v n)
        (T : @Formalism.BasicNotions.LocLat G inst inst_1 Qp LL O inst_2 inst_20 inst_21 inst_23 inst_24 inst_22) (i : ZMod n)
        (j M X σ : Nat) ↦
      @Submodule.span (@Formalism.BasicNotions.LetA O inst_23 n)
        (@Formalism.BasicNotions.LocWach.DD G inst inst_1 Qp K₀ K inst_2 inst_3 inst_4 inst_5 inst_6 inst_7 inst_8 B BdR inst_9 inst_10
          inst_11 inst_12 inst_13 inst_14 inst_15 inst_16 inst_17 inst_18 inst_19 PD LL O inst_20 inst_21 inst_23 inst_24
          inst_22 v n W T)
        (@Pi.semiring (ZMod n) (fun (a : ZMod n) ↦ PowerSeries O) fun (i : ZMod n) ↦
          @MvPowerSeries.instSemiring Unit O (@CommSemiring.toSemiring O (@CommRing.toCommSemiring O inst_23)))
        (@AddCommGroup.toAddCommMonoid
          (@Formalism.BasicNotions.LocWach.DD G inst inst_1 Qp K₀ K inst_2 inst_3 inst_4 inst_5 inst_6 inst_7 inst_8 B BdR inst_9 inst_10
            inst_11 inst_12 inst_13 inst_14 inst_15 inst_16 inst_17 inst_18 inst_19 PD LL O inst_20 inst_21 inst_23 inst_24
            inst_22 v n W T)
          (@Formalism.BasicNotions.LocWach.ddAcg G inst inst_1 Qp K₀ K inst_2 inst_3 inst_4 inst_5 inst_6 inst_7 inst_8 B BdR inst_9
            inst_10 inst_11 inst_12 inst_13 inst_14 inst_15 inst_16 inst_17 inst_18 inst_19 PD LL O inst_20 inst_21 inst_23
            inst_24 inst_22 v n W T))
        (@Formalism.BasicNotions.LocWach.ddModA G inst inst_1 Qp K₀ K inst_2 inst_3 inst_4 inst_5 inst_6 inst_7 inst_8 B BdR inst_9
          inst_10 inst_11 inst_12 inst_13 inst_14 inst_15 inst_16 inst_17 inst_18 inst_19 PD LL O inst_20 inst_21 inst_23
          inst_24 inst_22 v n W T)
        (@Set.ofPred
          (@Formalism.BasicNotions.LocWach.DD G inst inst_1 Qp K₀ K inst_2 inst_3 inst_4 inst_5 inst_6 inst_7 inst_8 B BdR inst_9 inst_10
            inst_11 inst_12 inst_13 inst_14 inst_15 inst_16 inst_17 inst_18 inst_19 PD LL O inst_20 inst_21 inst_23 inst_24
            inst_22 v n W T)
          fun
            (z :
              @Formalism.BasicNotions.LocWach.DD G inst inst_1 Qp K₀ K inst_2 inst_3 inst_4 inst_5 inst_6 inst_7 inst_8 B BdR inst_9
                inst_10 inst_11 inst_12 inst_13 inst_14 inst_15 inst_16 inst_17 inst_18 inst_19 PD LL O inst_20 inst_21
                inst_23 inst_24 inst_22 v n W T) ↦
          ∃ (w :
            @Formalism.BasicNotions.LocWach.DD G inst inst_1 Qp K₀ K inst_2 inst_3 inst_4 inst_5 inst_6 inst_7 inst_8 B BdR inst_9 inst_10
              inst_11 inst_12 inst_13 inst_14 inst_15 inst_16 inst_17 inst_18 inst_19 PD LL O inst_20 inst_21 inst_23
              inst_24 inst_22 v n W T),
            And
              (@Membership.mem
                (@Formalism.BasicNotions.LocWach.DD G inst inst_1 Qp K₀ K inst_2 inst_3 inst_4 inst_5 inst_6 inst_7 inst_8 B BdR inst_9
                  inst_10 inst_11 inst_12 inst_13 inst_14 inst_15 inst_16 inst_17 inst_18 inst_19 PD LL O inst_20 inst_21
                  inst_23 inst_24 inst_22 v n W T)
                (@Submodule (@Formalism.BasicNotions.LetA O inst_23 n)
                  (@Formalism.BasicNotions.LocWach.DD G inst inst_1 Qp K₀ K inst_2 inst_3 inst_4 inst_5 inst_6 inst_7 inst_8 B BdR inst_9
                    inst_10 inst_11 inst_12 inst_13 inst_14 inst_15 inst_16 inst_17 inst_18 inst_19 PD LL O inst_20 inst_21
                    inst_23 inst_24 inst_22 v n W T)
                  (@Pi.semiring (ZMod n) (fun (a : ZMod n) ↦ PowerSeries O) fun (i : ZMod n) ↦
                    @MvPowerSeries.instSemiring Unit O (@CommSemiring.toSemiring O (@CommRing.toCommSemiring O inst_23)))
                  (@AddCommGroup.toAddCommMonoid
                    (@Formalism.BasicNotions.LocWach.DD G inst inst_1 Qp K₀ K inst_2 inst_3 inst_4 inst_5 inst_6 inst_7 inst_8 B BdR
                      inst_9 inst_10 inst_11 inst_12 inst_13 inst_14 inst_15 inst_16 inst_17 inst_18 inst_19 PD LL O inst_20
                      inst_21 inst_23 inst_24 inst_22 v n W T)
                    (@Formalism.BasicNotions.LocWach.ddAcg G inst inst_1 Qp K₀ K inst_2 inst_3 inst_4 inst_5 inst_6 inst_7 inst_8 B BdR
                      inst_9 inst_10 inst_11 inst_12 inst_13 inst_14 inst_15 inst_16 inst_17 inst_18 inst_19 PD LL O inst_20
                      inst_21 inst_23 inst_24 inst_22 v n W T))
                  (@Formalism.BasicNotions.LocWach.ddModA G inst inst_1 Qp K₀ K inst_2 inst_3 inst_4 inst_5 inst_6 inst_7 inst_8 B BdR
                    inst_9 inst_10 inst_11 inst_12 inst_13 inst_14 inst_15 inst_16 inst_17 inst_18 inst_19 PD LL O inst_20
                    inst_21 inst_23 inst_24 inst_22 v n W T))
                (@SetLike.instMembership
                  (@Submodule (@Formalism.BasicNotions.LetA O inst_23 n)
                    (@Formalism.BasicNotions.LocWach.DD G inst inst_1 Qp K₀ K inst_2 inst_3 inst_4 inst_5 inst_6 inst_7 inst_8 B BdR
                      inst_9 inst_10 inst_11 inst_12 inst_13 inst_14 inst_15 inst_16 inst_17 inst_18 inst_19 PD LL O inst_20
                      inst_21 inst_23 inst_24 inst_22 v n W T)
                    (@Pi.semiring (ZMod n) (fun (a : ZMod n) ↦ PowerSeries O) fun (i : ZMod n) ↦
                      @MvPowerSeries.instSemiring Unit O (@CommSemiring.toSemiring O (@CommRing.toCommSemiring O inst_23)))
                    (@AddCommGroup.toAddCommMonoid
                      (@Formalism.BasicNotions.LocWach.DD G inst inst_1 Qp K₀ K inst_2 inst_3 inst_4 inst_5 inst_6 inst_7 inst_8 B BdR
                        inst_9 inst_10 inst_11 inst_12 inst_13 inst_14 inst_15 inst_16 inst_17 inst_18 inst_19 PD LL O
                        inst_20 inst_21 inst_23 inst_24 inst_22 v n W T)
                      (@Formalism.BasicNotions.LocWach.ddAcg G inst inst_1 Qp K₀ K inst_2 inst_3 inst_4 inst_5 inst_6 inst_7 inst_8 B BdR
                        inst_9 inst_10 inst_11 inst_12 inst_13 inst_14 inst_15 inst_16 inst_17 inst_18 inst_19 PD LL O
                        inst_20 inst_21 inst_23 inst_24 inst_22 v n W T))
                    (@Formalism.BasicNotions.LocWach.ddModA G inst inst_1 Qp K₀ K inst_2 inst_3 inst_4 inst_5 inst_6 inst_7 inst_8 B BdR
                      inst_9 inst_10 inst_11 inst_12 inst_13 inst_14 inst_15 inst_16 inst_17 inst_18 inst_19 PD LL O inst_20
                      inst_21 inst_23 inst_24 inst_22 v n W T))
                  (@Formalism.BasicNotions.LocWach.DD G inst inst_1 Qp K₀ K inst_2 inst_3 inst_4 inst_5 inst_6 inst_7 inst_8 B BdR inst_9
                    inst_10 inst_11 inst_12 inst_13 inst_14 inst_15 inst_16 inst_17 inst_18 inst_19 PD LL O inst_20 inst_21
                    inst_23 inst_24 inst_22 v n W T)
                  (@Submodule.setLike (@Formalism.BasicNotions.LetA O inst_23 n)
                    (@Formalism.BasicNotions.LocWach.DD G inst inst_1 Qp K₀ K inst_2 inst_3 inst_4 inst_5 inst_6 inst_7 inst_8 B BdR
                      inst_9 inst_10 inst_11 inst_12 inst_13 inst_14 inst_15 inst_16 inst_17 inst_18 inst_19 PD LL O inst_20
                      inst_21 inst_23 inst_24 inst_22 v n W T)
                    (@Pi.semiring (ZMod n) (fun (a : ZMod n) ↦ PowerSeries O) fun (i : ZMod n) ↦
                      @MvPowerSeries.instSemiring Unit O (@CommSemiring.toSemiring O (@CommRing.toCommSemiring O inst_23)))
                    (@AddCommGroup.toAddCommMonoid
                      (@Formalism.BasicNotions.LocWach.DD G inst inst_1 Qp K₀ K inst_2 inst_3 inst_4 inst_5 inst_6 inst_7 inst_8 B BdR
                        inst_9 inst_10 inst_11 inst_12 inst_13 inst_14 inst_15 inst_16 inst_17 inst_18 inst_19 PD LL O
                        inst_20 inst_21 inst_23 inst_24 inst_22 v n W T)
                      (@Formalism.BasicNotions.LocWach.ddAcg G inst inst_1 Qp K₀ K inst_2 inst_3 inst_4 inst_5 inst_6 inst_7 inst_8 B BdR
                        inst_9 inst_10 inst_11 inst_12 inst_13 inst_14 inst_15 inst_16 inst_17 inst_18 inst_19 PD LL O
                        inst_20 inst_21 inst_23 inst_24 inst_22 v n W T))
                    (@Formalism.BasicNotions.LocWach.ddModA G inst inst_1 Qp K₀ K inst_2 inst_3 inst_4 inst_5 inst_6 inst_7 inst_8 B BdR
                      inst_9 inst_10 inst_11 inst_12 inst_13 inst_14 inst_15 inst_16 inst_17 inst_18 inst_19 PD LL O inst_20
                      inst_21 inst_23 inst_24 inst_22 v n W T)))
                (@Formalism.BasicNotions.LocWach.N G inst inst_1 Qp K₀ K inst_2 inst_3 inst_4 inst_5 inst_6 inst_7 inst_8 B BdR inst_9
                  inst_10 inst_11 inst_12 inst_13 inst_14 inst_15 inst_16 inst_17 inst_18 inst_19 PD LL O inst_20 inst_21
                  inst_23 inst_24 inst_22 v n W T)
                w)
              (And
                (@Formalism.MainNotions.CrystallineLiftingInputs.InI G inst inst_1 Qp K₀ K inst_2 inst_3 inst_4 inst_5 inst_6 inst_7 inst_8 B BdR inst_9
                  inst_10 inst_11 inst_12 inst_13 inst_14 inst_15 inst_16 inst_17 inst_18 inst_19 PD LL O inst_20 inst_21
                  inst_22 inst_23 inst_24 v n W T i w)
                (@Formalism.MainNotions.CrystallineLiftingInputs.IsTrunc G inst inst_1 Qp K₀ K inst_2 inst_3 inst_4 inst_5 inst_6 inst_7 inst_8 B BdR inst_9
                  inst_10 inst_11 inst_12 inst_13 inst_14 inst_15 inst_16 inst_17 inst_18 inst_19 PD LL O inst_20 inst_21
                  inst_22 inst_23 inst_24 v n W T i j M X σ w z)))
section SlopeTestRemainingChoices
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.CrystallineLiftingInputs Formalism.MainNotions.LiftingTheory
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
noncomputable def N0 (W : LocWach PD LL O v n) (T : LocLat G Qp LL O) (i : ZMod n) :
    Submodule O (W.DD T) :=
  W.NΔ T ⊓ (W.Nl T i).restrictScalars O
end SlopeTestRemainingChoices


