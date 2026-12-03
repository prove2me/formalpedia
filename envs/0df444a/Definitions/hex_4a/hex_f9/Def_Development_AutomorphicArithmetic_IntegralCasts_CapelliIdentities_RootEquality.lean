-- Prove2me | Definitions.hex_4a.hex_f9.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_RootEquality
-- name    : Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_RootEquality
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-02T21:29:33.053678+00:00
-- url     : https://prove2.me/theorems/4af96524-71df-50bb-b364-509874ec216b
-- title:
--   Root Equality
-- statement:
--   Definitions and structural lemmas for Root Equality, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/RootEquality.lean

import Mathlib
import Definitions.hex_37.hex_b5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_ResMapBijective
import Definitions.hex_9d.hex_20.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_CoboundaryCriterion
import Theorems.hex_24.hex_6c.Thm_UpperTheory_V_Alg_Lift_map_hom
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] UpperTheory.V.Alg.Lift.map_hom


set_option autoImplicit false
@[reducible] noncomputable def UpperTheory.Reformulated.B.RootEquality.G.{u_1, u_2} :
    (F : Type u_1) →
      (Ω : Type u_2) →
        [inst : Field F] →
          [inst_1 : Field Ω] →
            [@Algebra F Ω (@Semifield.toCommSemiring F (@Field.toSemifield F inst))
                  (@DivisionSemiring.toSemiring Ω (@Semifield.toDivisionSemiring Ω (@Field.toSemifield Ω inst_1)))] →
              Type u_2 :=
    fun (F : Type u_1) (Ω : Type u_2) [inst : Field F] [inst_1 : Field Ω]
        [inst_2 :
          @Algebra F Ω (@Semifield.toCommSemiring F (@Field.toSemifield F inst))
            (@DivisionSemiring.toSemiring Ω (@Semifield.toDivisionSemiring Ω (@Field.toSemifield Ω inst_1)))] ↦
      @AlgEquiv F Ω Ω (@Semifield.toCommSemiring F (@Field.toSemifield F inst))
        (@DivisionSemiring.toSemiring Ω (@Semifield.toDivisionSemiring Ω (@Field.toSemifield Ω inst_1)))
        (@DivisionSemiring.toSemiring Ω (@Semifield.toDivisionSemiring Ω (@Field.toSemifield Ω inst_1))) inst_2 inst_2
noncomputable def UpperTheory.Reformulated.B.RootEquality.Dec.{u_1, u_2} :
    {F : Type u_1} →
      {Ω : Type u_2} →
        [inst : Field F] →
          [inst_1 : Field Ω] →
            [inst_2 :
                @Algebra F Ω (@Semifield.toCommSemiring F (@Field.toSemifield F inst))
                  (@DivisionSemiring.toSemiring Ω (@Semifield.toDivisionSemiring Ω (@Field.toSemifield Ω inst_1)))] →
              @ValuationSubring Ω inst_1 →
                @Subgroup (@UpperTheory.Reformulated.B.RootEquality.G F Ω inst inst_1 inst_2)
                  (@AlgEquiv.aut F Ω (@Semifield.toCommSemiring F (@Field.toSemifield F inst))
                    (@DivisionSemiring.toSemiring Ω (@Semifield.toDivisionSemiring Ω (@Field.toSemifield Ω inst_1))) inst_2) :=
    fun {F : Type u_1} {Ω : Type u_2} [inst : Field F] [inst_1 : Field Ω]
        [inst_2 :
          @Algebra F Ω (@Semifield.toCommSemiring F (@Field.toSemifield F inst))
            (@DivisionSemiring.toSemiring Ω (@Semifield.toDivisionSemiring Ω (@Field.toSemifield Ω inst_1)))]
        (A : @ValuationSubring Ω inst_1) ↦
      @ValuationSubring.decompositionSubgroup F Ω inst inst_1 inst_2 A
noncomputable def UpperTheory.Reformulated.B.RootEquality.IsPlaceOver.{u_1, u_2} :
    {F : Type u_1} →
      {Ω : Type u_2} →
        [inst : Field F] →
          [inst_1 : Field Ω] →
            [@Algebra F Ω (@Semifield.toCommSemiring F (@Field.toSemifield F inst))
                  (@DivisionSemiring.toSemiring Ω (@Semifield.toDivisionSemiring Ω (@Field.toSemifield Ω inst_1)))] →
              @ValuationSubring Ω inst_1 →
                @IsDedekindDomain.HeightOneSpectrum (@NumberField.RingOfIntegers F inst)
                    (@NumberField.instCommRingRingOfIntegers F inst) →
                  Prop :=
    fun {F : Type u_1} {Ω : Type u_2} [inst : Field F] [inst_1 : Field Ω]
        [inst_2 :
          @Algebra F Ω (@Semifield.toCommSemiring F (@Field.toSemifield F inst))
            (@DivisionSemiring.toSemiring Ω (@Semifield.toDivisionSemiring Ω (@Field.toSemifield Ω inst_1)))]
        (A : @ValuationSubring Ω inst_1)
        (v :
          @IsDedekindDomain.HeightOneSpectrum (@NumberField.RingOfIntegers F inst)
            (@NumberField.instCommRingRingOfIntegers F inst)) ↦
      ∀ (x : @NumberField.RingOfIntegers F inst),
        Iff

          (@LT.lt (@ValuationSubring.ValueGroup Ω inst_1 A)
            (@Preorder.toLT (@ValuationSubring.ValueGroup Ω inst_1 A)
              (@PartialOrder.toPreorder (@ValuationSubring.ValueGroup Ω inst_1 A)
                (@SemilatticeInf.toPartialOrder (@ValuationSubring.ValueGroup Ω inst_1 A)
                  (@Lattice.toSemilatticeInf (@ValuationSubring.ValueGroup Ω inst_1 A)
                    (@DistribLattice.toLattice (@ValuationSubring.ValueGroup Ω inst_1 A)
                      (@instDistribLatticeOfLinearOrder (@ValuationSubring.ValueGroup Ω inst_1 A)
                        (@LinearOrderedCommMonoidWithZero.toLinearOrder (@ValuationSubring.ValueGroup Ω inst_1 A)
                          (@LinearOrderedCommGroupWithZero.toLinearOrderedCommMonoidWithZero
                            (@ValuationSubring.ValueGroup Ω inst_1 A)
                            (@ValuationSubring.instLinearOrderedCommGroupWithZeroValueGroup Ω inst_1 A)))))))))
            (@DFunLike.coe
              (@Valuation Ω (@ValuationSubring.ValueGroup Ω inst_1 A)
                (@LinearOrderedCommGroupWithZero.toLinearOrderedCommMonoidWithZero (@ValuationSubring.ValueGroup Ω inst_1 A)
                  (@ValuationSubring.instLinearOrderedCommGroupWithZeroValueGroup Ω inst_1 A))
                (@DivisionRing.toRing Ω (@Field.toDivisionRing Ω inst_1)))
              Ω (fun (x : Ω) ↦ @ValuationSubring.ValueGroup Ω inst_1 A)
              (@Valuation.instFunLike Ω (@ValuationSubring.ValueGroup Ω inst_1 A)
                (@DivisionRing.toRing Ω (@Field.toDivisionRing Ω inst_1))
                (@LinearOrderedCommGroupWithZero.toLinearOrderedCommMonoidWithZero (@ValuationSubring.ValueGroup Ω inst_1 A)
                  (@ValuationSubring.instLinearOrderedCommGroupWithZeroValueGroup Ω inst_1 A)))
              (@ValuationSubring.valuation Ω inst_1 A)
              (@DFunLike.coe
                (@RingHom F Ω
                  (@Semiring.toNonAssocSemiring F
                    (@CommSemiring.toSemiring F (@Semifield.toCommSemiring F (@Field.toSemifield F inst))))
                  (@Semiring.toNonAssocSemiring Ω
                    (@DivisionSemiring.toSemiring Ω (@Semifield.toDivisionSemiring Ω (@Field.toSemifield Ω inst_1)))))
                F (fun (x : F) ↦ Ω)
                (@RingHom.instFunLike F Ω
                  (@Semiring.toNonAssocSemiring F
                    (@CommSemiring.toSemiring F (@Semifield.toCommSemiring F (@Field.toSemifield F inst))))
                  (@Semiring.toNonAssocSemiring Ω
                    (@DivisionSemiring.toSemiring Ω (@Semifield.toDivisionSemiring Ω (@Field.toSemifield Ω inst_1)))))
                (@Algebra.algebraMap F Ω (@Semifield.toCommSemiring F (@Field.toSemifield F inst))
                  (@DivisionSemiring.toSemiring Ω (@Semifield.toDivisionSemiring Ω (@Field.toSemifield Ω inst_1))) inst_2)
                (@NumberField.RingOfIntegers.val F inst x)))
            (@OfNat.ofNat (@ValuationSubring.ValueGroup Ω inst_1 A) (nat_lit 1)
              (@One.toOfNat1 (@ValuationSubring.ValueGroup Ω inst_1 A)
                (@InvOneClass.toOne (@ValuationSubring.ValueGroup Ω inst_1 A)
                  (@DivInvOneMonoid.toInvOneClass (@ValuationSubring.ValueGroup Ω inst_1 A)
                    (@DivisionMonoid.toDivInvOneMonoid (@ValuationSubring.ValueGroup Ω inst_1 A)
                      (@DivisionCommMonoid.toDivisionMonoid (@ValuationSubring.ValueGroup Ω inst_1 A)
                        (@CommGroupWithZero.toDivisionCommMonoid (@ValuationSubring.ValueGroup Ω inst_1 A)
                          (@LinearOrderedCommGroupWithZero.toCommGroupWithZero (@ValuationSubring.ValueGroup Ω inst_1 A)
                            (@ValuationSubring.instLinearOrderedCommGroupWithZeroValueGroup Ω inst_1 A))))))))))
          (@Membership.mem (@NumberField.RingOfIntegers F inst)
            (@Ideal (@NumberField.RingOfIntegers F inst)
              (@CommSemiring.toSemiring (@NumberField.RingOfIntegers F inst)
                (@CommRing.toCommSemiring (@NumberField.RingOfIntegers F inst)
                  (@NumberField.instCommRingRingOfIntegers F inst))))
            (@SetLike.instMembership
              (@Ideal (@NumberField.RingOfIntegers F inst)
                (@CommSemiring.toSemiring (@NumberField.RingOfIntegers F inst)
                  (@CommRing.toCommSemiring (@NumberField.RingOfIntegers F inst)
                    (@NumberField.instCommRingRingOfIntegers F inst))))
              (@NumberField.RingOfIntegers F inst)
              (@Submodule.setLike (@NumberField.RingOfIntegers F inst) (@NumberField.RingOfIntegers F inst)
                (@CommSemiring.toSemiring (@NumberField.RingOfIntegers F inst)
                  (@CommRing.toCommSemiring (@NumberField.RingOfIntegers F inst)

                    (@NumberField.instCommRingRingOfIntegers F inst)))
                (@Semiring.toAddCommMonoid (@NumberField.RingOfIntegers F inst)
                  (@CommSemiring.toSemiring (@NumberField.RingOfIntegers F inst)
                    (@CommRing.toCommSemiring (@NumberField.RingOfIntegers F inst)
                      (@NumberField.instCommRingRingOfIntegers F inst))))
                (@Semiring.toModule (@NumberField.RingOfIntegers F inst)
                  (@CommSemiring.toSemiring (@NumberField.RingOfIntegers F inst)
                    (@CommRing.toCommSemiring (@NumberField.RingOfIntegers F inst)
                      (@NumberField.instCommRingRingOfIntegers F inst))))))
            (@IsDedekindDomain.HeightOneSpectrum.asIdeal (@NumberField.RingOfIntegers F inst)
              (@NumberField.instCommRingRingOfIntegers F inst) v)
            x)
noncomputable def UpperTheory.Reformulated.B.RootEquality.LC :
    {R Γ M : Type} →
      [inst : CommRing R] →
        [inst_1 : Group Γ] →
          [inst_2 : AddCommGroup M] →
            [inst_3 :
                @_root_.Module R M (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                  (@AddCommGroup.toAddCommMonoid M inst_2)] →
              @Representation R Γ M (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                  (@DivInvMonoid.toMonoid Γ (@Group.toDivInvMonoid Γ inst_1)) (@AddCommGroup.toAddCommMonoid M inst_2)
                  inst_3 →
                [TopologicalSpace Γ] → Prop :=
    fun {R Γ M : Type} [inst : CommRing R] [inst_1 : Group Γ] [inst_2 : AddCommGroup M]
        [inst_3 :
          @_root_.Module R M (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
            (@AddCommGroup.toAddCommMonoid M inst_2)]
        (ρ :
          @Representation R Γ M (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
            (@DivInvMonoid.toMonoid Γ (@Group.toDivInvMonoid Γ inst_1)) (@AddCommGroup.toAddCommMonoid M inst_2) inst_3)
        [inst_4 : TopologicalSpace Γ] ↦
      ∀ (m : M),
        @IsLocallyConstant Γ M inst_4 fun (g : Γ) ↦
          @DFunLike.coe
            (@LinearMap R R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
              (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
              (@RingHom.id R
                (@Semiring.toNonAssocSemiring R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))))
              M M (@AddCommGroup.toAddCommMonoid M inst_2) (@AddCommGroup.toAddCommMonoid M inst_2) inst_3 inst_3)
            M (fun (x : M) ↦ M)
            (@LinearMap.instFunLike R R M M (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
              (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst)) (@AddCommGroup.toAddCommMonoid M inst_2)
              (@AddCommGroup.toAddCommMonoid M inst_2) inst_3 inst_3
              (@RingHom.id R
                (@Semiring.toNonAssocSemiring R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst)))))
            (@DFunLike.coe
              (@Representation R Γ M (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                (@DivInvMonoid.toMonoid Γ (@Group.toDivInvMonoid Γ inst_1)) (@AddCommGroup.toAddCommMonoid M inst_2) inst_3)
              Γ
              (fun (x : Γ) ↦
                @LinearMap R R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                  (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                  (@RingHom.id R
                    (@Semiring.toNonAssocSemiring R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))))
                  M M (@AddCommGroup.toAddCommMonoid M inst_2) (@AddCommGroup.toAddCommMonoid M inst_2) inst_3 inst_3)
              (@MonoidHom.instFunLike Γ
                (@LinearMap R R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                  (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))

                  (@RingHom.id R
                    (@Semiring.toNonAssocSemiring R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))))
                  M M (@AddCommGroup.toAddCommMonoid M inst_2) (@AddCommGroup.toAddCommMonoid M inst_2) inst_3 inst_3)
                (@MulOneClass.toMulOne Γ
                  (@Monoid.toMulOneClass Γ (@DivInvMonoid.toMonoid Γ (@Group.toDivInvMonoid Γ inst_1))))
                (@MulOneClass.toMulOne
                  (@LinearMap R R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                    (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                    (@RingHom.id R
                      (@Semiring.toNonAssocSemiring R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))))
                    M M (@AddCommGroup.toAddCommMonoid M inst_2) (@AddCommGroup.toAddCommMonoid M inst_2) inst_3 inst_3)
                  (@MulZeroOneClass.toMulOneClass
                    (@LinearMap R R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                      (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                      (@RingHom.id R
                        (@Semiring.toNonAssocSemiring R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))))
                      M M (@AddCommGroup.toAddCommMonoid M inst_2) (@AddCommGroup.toAddCommMonoid M inst_2) inst_3 inst_3)
                    (@instMulZeroOneClassOfSemiring
                      (@LinearMap R R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                        (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                        (@RingHom.id R
                          (@Semiring.toNonAssocSemiring R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))))
                        M M (@AddCommGroup.toAddCommMonoid M inst_2) (@AddCommGroup.toAddCommMonoid M inst_2) inst_3 inst_3)
                      (@Module.End.instSemiring R M (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                        (@AddCommGroup.toAddCommMonoid M inst_2) inst_3)))))
              ρ g)
            m
theorem UpperTheory.Reformulated.B.RootEquality.aux5 :
    ∀ {R Γ M : Type} [inst : CommRing R] [inst_1 : Group Γ] [inst_2 : AddCommGroup M]
      [inst_3 :
        @_root_.Module R M (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
          (@AddCommGroup.toAddCommMonoid M inst_2)]
      (ρ :
        @Representation R Γ M (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
          (@DivInvMonoid.toMonoid Γ (@Group.toDivInvMonoid Γ inst_1)) (@AddCommGroup.toAddCommMonoid M inst_2) inst_3)
      [inst_4 : TopologicalSpace Γ] {x y : Γ → M},
      @Membership.mem (Γ → M) (Set (Γ → M)) (@Set.instMembership (Γ → M))
          (@Set.ofPred (Γ → M) fun (z : Γ → M) ↦
            And (@IsLocallyConstant Γ M inst_4 z)
              (∀ (g h : Γ),
                @Eq M
                  (z
                    (@HMul.hMul Γ Γ Γ
                      (@instHMul Γ
                        (@MulOne.toMul Γ
                          (@MulOneClass.toMulOne Γ
                            (@Monoid.toMulOneClass Γ (@DivInvMonoid.toMonoid Γ (@Group.toDivInvMonoid Γ inst_1))))))
                      g h))
                  (@HAdd.hAdd M M M
                    (@instHAdd M
                      (@AddCommMagma.toAdd M
                        (@AddCommSemigroup.toAddCommMagma M
                          (@AddCommMonoid.toAddCommSemigroup M (@AddCommGroup.toAddCommMonoid M inst_2)))))
                    (z g)
                    (@DFunLike.coe
                      (@LinearMap R R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                        (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                        (@RingHom.id R
                          (@Semiring.toNonAssocSemiring R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))))

                        M M (@AddCommGroup.toAddCommMonoid M inst_2) (@AddCommGroup.toAddCommMonoid M inst_2) inst_3 inst_3)
                      M (fun (x : M) ↦ M)
                      (@LinearMap.instFunLike R R M M (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                        (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                        (@AddCommGroup.toAddCommMonoid M inst_2) (@AddCommGroup.toAddCommMonoid M inst_2) inst_3 inst_3
                        (@RingHom.id R
                          (@Semiring.toNonAssocSemiring R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst)))))
                      (@DFunLike.coe
                        (@Representation R Γ M (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                          (@DivInvMonoid.toMonoid Γ (@Group.toDivInvMonoid Γ inst_1))
                          (@AddCommGroup.toAddCommMonoid M inst_2) inst_3)
                        Γ
                        (fun (x : Γ) ↦
                          @LinearMap R R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                            (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                            (@RingHom.id R
                              (@Semiring.toNonAssocSemiring R
                                (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))))
                            M M (@AddCommGroup.toAddCommMonoid M inst_2) (@AddCommGroup.toAddCommMonoid M inst_2) inst_3
                            inst_3)
                        (@MonoidHom.instFunLike Γ
                          (@LinearMap R R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                            (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                            (@RingHom.id R
                              (@Semiring.toNonAssocSemiring R
                                (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))))
                            M M (@AddCommGroup.toAddCommMonoid M inst_2) (@AddCommGroup.toAddCommMonoid M inst_2) inst_3
                            inst_3)
                          (@MulOneClass.toMulOne Γ
                            (@Monoid.toMulOneClass Γ (@DivInvMonoid.toMonoid Γ (@Group.toDivInvMonoid Γ inst_1))))
                          (@MulOneClass.toMulOne
                            (@LinearMap R R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                              (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                              (@RingHom.id R
                                (@Semiring.toNonAssocSemiring R
                                  (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))))
                              M M (@AddCommGroup.toAddCommMonoid M inst_2) (@AddCommGroup.toAddCommMonoid M inst_2) inst_3
                              inst_3)
                            (@MulZeroOneClass.toMulOneClass
                              (@LinearMap R R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                                (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                                (@RingHom.id R
                                  (@Semiring.toNonAssocSemiring R
                                    (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))))
                                M M (@AddCommGroup.toAddCommMonoid M inst_2) (@AddCommGroup.toAddCommMonoid M inst_2) inst_3
                                inst_3)
                              (@instMulZeroOneClassOfSemiring
                                (@LinearMap R R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                                  (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                                  (@RingHom.id R
                                    (@Semiring.toNonAssocSemiring R
                                      (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))))
                                  M M (@AddCommGroup.toAddCommMonoid M inst_2) (@AddCommGroup.toAddCommMonoid M inst_2)
                                  inst_3 inst_3)
                                (@Module.End.instSemiring R M (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                                  (@AddCommGroup.toAddCommMonoid M inst_2) inst_3)))))
                        ρ g)
                      (z h)))))
          x →
        @Membership.mem (Γ → M) (Set (Γ → M)) (@Set.instMembership (Γ → M))

            (@Set.ofPred (Γ → M) fun (z : Γ → M) ↦
              And (@IsLocallyConstant Γ M inst_4 z)
                (∀ (g h : Γ),
                  @Eq M
                    (z
                      (@HMul.hMul Γ Γ Γ
                        (@instHMul Γ
                          (@MulOne.toMul Γ
                            (@MulOneClass.toMulOne Γ
                              (@Monoid.toMulOneClass Γ (@DivInvMonoid.toMonoid Γ (@Group.toDivInvMonoid Γ inst_1))))))
                        g h))
                    (@HAdd.hAdd M M M
                      (@instHAdd M
                        (@AddCommMagma.toAdd M
                          (@AddCommSemigroup.toAddCommMagma M
                            (@AddCommMonoid.toAddCommSemigroup M (@AddCommGroup.toAddCommMonoid M inst_2)))))
                      (z g)
                      (@DFunLike.coe
                        (@LinearMap R R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                          (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                          (@RingHom.id R
                            (@Semiring.toNonAssocSemiring R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))))
                          M M (@AddCommGroup.toAddCommMonoid M inst_2) (@AddCommGroup.toAddCommMonoid M inst_2) inst_3
                          inst_3)
                        M (fun (x : M) ↦ M)
                        (@LinearMap.instFunLike R R M M (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                          (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                          (@AddCommGroup.toAddCommMonoid M inst_2) (@AddCommGroup.toAddCommMonoid M inst_2) inst_3 inst_3
                          (@RingHom.id R
                            (@Semiring.toNonAssocSemiring R
                              (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst)))))
                        (@DFunLike.coe
                          (@Representation R Γ M (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                            (@DivInvMonoid.toMonoid Γ (@Group.toDivInvMonoid Γ inst_1))
                            (@AddCommGroup.toAddCommMonoid M inst_2) inst_3)
                          Γ
                          (fun (x : Γ) ↦
                            @LinearMap R R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                              (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                              (@RingHom.id R
                                (@Semiring.toNonAssocSemiring R
                                  (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))))
                              M M (@AddCommGroup.toAddCommMonoid M inst_2) (@AddCommGroup.toAddCommMonoid M inst_2) inst_3
                              inst_3)
                          (@MonoidHom.instFunLike Γ
                            (@LinearMap R R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                              (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                              (@RingHom.id R
                                (@Semiring.toNonAssocSemiring R
                                  (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))))
                              M M (@AddCommGroup.toAddCommMonoid M inst_2) (@AddCommGroup.toAddCommMonoid M inst_2) inst_3
                              inst_3)
                            (@MulOneClass.toMulOne Γ
                              (@Monoid.toMulOneClass Γ (@DivInvMonoid.toMonoid Γ (@Group.toDivInvMonoid Γ inst_1))))
                            (@MulOneClass.toMulOne
                              (@LinearMap R R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                                (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                                (@RingHom.id R
                                  (@Semiring.toNonAssocSemiring R
                                    (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))))

                                M M (@AddCommGroup.toAddCommMonoid M inst_2) (@AddCommGroup.toAddCommMonoid M inst_2) inst_3
                                inst_3)
                              (@MulZeroOneClass.toMulOneClass
                                (@LinearMap R R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                                  (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                                  (@RingHom.id R
                                    (@Semiring.toNonAssocSemiring R
                                      (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))))
                                  M M (@AddCommGroup.toAddCommMonoid M inst_2) (@AddCommGroup.toAddCommMonoid M inst_2)
                                  inst_3 inst_3)
                                (@instMulZeroOneClassOfSemiring
                                  (@LinearMap R R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                                    (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                                    (@RingHom.id R
                                      (@Semiring.toNonAssocSemiring R
                                        (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))))
                                    M M (@AddCommGroup.toAddCommMonoid M inst_2) (@AddCommGroup.toAddCommMonoid M inst_2)
                                    inst_3 inst_3)
                                  (@Module.End.instSemiring R M
                                    (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                                    (@AddCommGroup.toAddCommMonoid M inst_2) inst_3)))))
                          ρ g)
                        (z h)))))
            y →
          @Membership.mem (Γ → M) (Set (Γ → M)) (@Set.instMembership (Γ → M))
            (@Set.ofPred (Γ → M) fun (z : Γ → M) ↦
              And (@IsLocallyConstant Γ M inst_4 z)
                (∀ (g h : Γ),
                  @Eq M
                    (z
                      (@HMul.hMul Γ Γ Γ
                        (@instHMul Γ
                          (@MulOne.toMul Γ
                            (@MulOneClass.toMulOne Γ
                              (@Monoid.toMulOneClass Γ (@DivInvMonoid.toMonoid Γ (@Group.toDivInvMonoid Γ inst_1))))))
                        g h))
                    (@HAdd.hAdd M M M
                      (@instHAdd M
                        (@AddCommMagma.toAdd M
                          (@AddCommSemigroup.toAddCommMagma M
                            (@AddCommMonoid.toAddCommSemigroup M (@AddCommGroup.toAddCommMonoid M inst_2)))))
                      (z g)
                      (@DFunLike.coe
                        (@LinearMap R R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                          (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                          (@RingHom.id R
                            (@Semiring.toNonAssocSemiring R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))))
                          M M (@AddCommGroup.toAddCommMonoid M inst_2) (@AddCommGroup.toAddCommMonoid M inst_2) inst_3
                          inst_3)
                        M (fun (x : M) ↦ M)
                        (@LinearMap.instFunLike R R M M (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                          (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                          (@AddCommGroup.toAddCommMonoid M inst_2) (@AddCommGroup.toAddCommMonoid M inst_2) inst_3 inst_3
                          (@RingHom.id R
                            (@Semiring.toNonAssocSemiring R
                              (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst)))))
                        (@DFunLike.coe
                          (@Representation R Γ M (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                            (@DivInvMonoid.toMonoid Γ (@Group.toDivInvMonoid Γ inst_1))
                            (@AddCommGroup.toAddCommMonoid M inst_2) inst_3)

                          Γ
                          (fun (x : Γ) ↦
                            @LinearMap R R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                              (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                              (@RingHom.id R
                                (@Semiring.toNonAssocSemiring R
                                  (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))))
                              M M (@AddCommGroup.toAddCommMonoid M inst_2) (@AddCommGroup.toAddCommMonoid M inst_2) inst_3
                              inst_3)
                          (@MonoidHom.instFunLike Γ
                            (@LinearMap R R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                              (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                              (@RingHom.id R
                                (@Semiring.toNonAssocSemiring R
                                  (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))))
                              M M (@AddCommGroup.toAddCommMonoid M inst_2) (@AddCommGroup.toAddCommMonoid M inst_2) inst_3
                              inst_3)
                            (@MulOneClass.toMulOne Γ
                              (@Monoid.toMulOneClass Γ (@DivInvMonoid.toMonoid Γ (@Group.toDivInvMonoid Γ inst_1))))
                            (@MulOneClass.toMulOne
                              (@LinearMap R R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                                (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                                (@RingHom.id R
                                  (@Semiring.toNonAssocSemiring R
                                    (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))))
                                M M (@AddCommGroup.toAddCommMonoid M inst_2) (@AddCommGroup.toAddCommMonoid M inst_2) inst_3
                                inst_3)
                              (@MulZeroOneClass.toMulOneClass
                                (@LinearMap R R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                                  (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                                  (@RingHom.id R
                                    (@Semiring.toNonAssocSemiring R
                                      (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))))
                                  M M (@AddCommGroup.toAddCommMonoid M inst_2) (@AddCommGroup.toAddCommMonoid M inst_2)
                                  inst_3 inst_3)
                                (@instMulZeroOneClassOfSemiring
                                  (@LinearMap R R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                                    (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                                    (@RingHom.id R
                                      (@Semiring.toNonAssocSemiring R
                                        (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))))
                                    M M (@AddCommGroup.toAddCommMonoid M inst_2) (@AddCommGroup.toAddCommMonoid M inst_2)
                                    inst_3 inst_3)
                                  (@Module.End.instSemiring R M
                                    (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                                    (@AddCommGroup.toAddCommMonoid M inst_2) inst_3)))))
                          ρ g)
                        (z h)))))
            (@HAdd.hAdd (Γ → M) (Γ → M) (Γ → M)
              (@instHAdd (Γ → M)
                (@AddZero.toAdd (Γ → M)
                  (@AddZeroClass.toAddZero (Γ → M)
                    (@AddMonoid.toAddZeroClass (Γ → M)
                      (@AddCommMonoid.toAddMonoid (Γ → M)
                        (@Pi.addCommMonoid Γ (fun (a : Γ) ↦ M) fun (i : Γ) ↦ @AddCommGroup.toAddCommMonoid M inst_2))))))
              x y) := by
  exact fun ρ _ _ _ hx hy ↦ ⟨hx.1.add hy.1, fun g h ↦ by
    simp only [Pi.add_apply, hx.2 g h, hy.2 g h, map_add]; abel⟩
theorem UpperTheory.Reformulated.B.RootEquality.aux6 :
    ∀ {R Γ M : Type} [inst : CommRing R] [inst_1 : Group Γ] [inst_2 : AddCommGroup M]

      [inst_3 :
        @_root_.Module R M (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
          (@AddCommGroup.toAddCommMonoid M inst_2)]
      (ρ :
        @Representation R Γ M (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
          (@DivInvMonoid.toMonoid Γ (@Group.toDivInvMonoid Γ inst_1)) (@AddCommGroup.toAddCommMonoid M inst_2) inst_3)
      [inst_4 : TopologicalSpace Γ],
      And
        (@IsLocallyConstant Γ M inst_4
          (@OfNat.ofNat (Γ → M) (nat_lit 0)
            (@Zero.toOfNat0 (Γ → M)
              (@AddZero.toZero (Γ → M)
                (@AddZeroClass.toAddZero (Γ → M)
                  (@AddMonoid.toAddZeroClass (Γ → M)
                    (@AddCommMonoid.toAddMonoid (Γ → M)
                      (@Pi.addCommMonoid Γ (fun (a : Γ) ↦ M) fun (i : Γ) ↦ @AddCommGroup.toAddCommMonoid M inst_2))))))))
        (∀ (g h : Γ),
          @Eq M
            (@OfNat.ofNat (Γ → M) (nat_lit 0)
              (@Zero.toOfNat0 (Γ → M)
                (@AddZero.toZero (Γ → M)
                  (@AddZeroClass.toAddZero (Γ → M)
                    (@AddMonoid.toAddZeroClass (Γ → M)
                      (@AddCommMonoid.toAddMonoid (Γ → M)
                        (@Pi.addCommMonoid Γ (fun (a : Γ) ↦ M) fun (i : Γ) ↦ @AddCommGroup.toAddCommMonoid M inst_2))))))
              (@HMul.hMul Γ Γ Γ
                (@instHMul Γ
                  (@MulOne.toMul Γ
                    (@MulOneClass.toMulOne Γ
                      (@Monoid.toMulOneClass Γ (@DivInvMonoid.toMonoid Γ (@Group.toDivInvMonoid Γ inst_1))))))
                g h))
            (@HAdd.hAdd M M M
              (@instHAdd M
                (@AddCommMagma.toAdd M
                  (@AddCommSemigroup.toAddCommMagma M
                    (@AddCommMonoid.toAddCommSemigroup M (@AddCommGroup.toAddCommMonoid M inst_2)))))
              (@OfNat.ofNat (Γ → M) (nat_lit 0)
                (@Zero.toOfNat0 (Γ → M)
                  (@AddZero.toZero (Γ → M)
                    (@AddZeroClass.toAddZero (Γ → M)
                      (@AddMonoid.toAddZeroClass (Γ → M)
                        (@AddCommMonoid.toAddMonoid (Γ → M)
                          (@Pi.addCommMonoid Γ (fun (a : Γ) ↦ M) fun (i : Γ) ↦ @AddCommGroup.toAddCommMonoid M inst_2))))))
                g)
              (@DFunLike.coe
                (@LinearMap R R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                  (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                  (@RingHom.id R
                    (@Semiring.toNonAssocSemiring R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))))
                  M M (@AddCommGroup.toAddCommMonoid M inst_2) (@AddCommGroup.toAddCommMonoid M inst_2) inst_3 inst_3)
                M (fun (x : M) ↦ M)
                (@LinearMap.instFunLike R R M M (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                  (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst)) (@AddCommGroup.toAddCommMonoid M inst_2)
                  (@AddCommGroup.toAddCommMonoid M inst_2) inst_3 inst_3
                  (@RingHom.id R
                    (@Semiring.toNonAssocSemiring R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst)))))
                (@DFunLike.coe
                  (@Representation R Γ M (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                    (@DivInvMonoid.toMonoid Γ (@Group.toDivInvMonoid Γ inst_1)) (@AddCommGroup.toAddCommMonoid M inst_2)
                    inst_3)

                  Γ
                  (fun (x : Γ) ↦
                    @LinearMap R R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                      (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                      (@RingHom.id R
                        (@Semiring.toNonAssocSemiring R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))))
                      M M (@AddCommGroup.toAddCommMonoid M inst_2) (@AddCommGroup.toAddCommMonoid M inst_2) inst_3 inst_3)
                  (@MonoidHom.instFunLike Γ
                    (@LinearMap R R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                      (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                      (@RingHom.id R
                        (@Semiring.toNonAssocSemiring R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))))
                      M M (@AddCommGroup.toAddCommMonoid M inst_2) (@AddCommGroup.toAddCommMonoid M inst_2) inst_3 inst_3)
                    (@MulOneClass.toMulOne Γ
                      (@Monoid.toMulOneClass Γ (@DivInvMonoid.toMonoid Γ (@Group.toDivInvMonoid Γ inst_1))))
                    (@MulOneClass.toMulOne
                      (@LinearMap R R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                        (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                        (@RingHom.id R
                          (@Semiring.toNonAssocSemiring R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))))
                        M M (@AddCommGroup.toAddCommMonoid M inst_2) (@AddCommGroup.toAddCommMonoid M inst_2) inst_3 inst_3)
                      (@MulZeroOneClass.toMulOneClass
                        (@LinearMap R R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                          (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                          (@RingHom.id R
                            (@Semiring.toNonAssocSemiring R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))))
                          M M (@AddCommGroup.toAddCommMonoid M inst_2) (@AddCommGroup.toAddCommMonoid M inst_2) inst_3
                          inst_3)
                        (@instMulZeroOneClassOfSemiring
                          (@LinearMap R R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                            (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                            (@RingHom.id R
                              (@Semiring.toNonAssocSemiring R
                                (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))))
                            M M (@AddCommGroup.toAddCommMonoid M inst_2) (@AddCommGroup.toAddCommMonoid M inst_2) inst_3
                            inst_3)
                          (@Module.End.instSemiring R M (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                            (@AddCommGroup.toAddCommMonoid M inst_2) inst_3)))))
                  ρ g)
                (@OfNat.ofNat (Γ → M) (nat_lit 0)
                  (@Zero.toOfNat0 (Γ → M)
                    (@AddZero.toZero (Γ → M)
                      (@AddZeroClass.toAddZero (Γ → M)
                        (@AddMonoid.toAddZeroClass (Γ → M)
                          (@AddCommMonoid.toAddMonoid (Γ → M)
                            (@Pi.addCommMonoid Γ (fun (a : Γ) ↦ M) fun (i : Γ) ↦
                              @AddCommGroup.toAddCommMonoid M inst_2))))))
                  h)))) := by
  exact fun ρ _ ↦ ⟨IsLocallyConstant.const _, fun g h ↦ by simp⟩
theorem UpperTheory.Reformulated.B.RootEquality.aux7 :
    ∀ {R Γ M : Type} [inst : CommRing R] [inst_1 : Group Γ] [inst_2 : AddCommGroup M]
      [inst_3 :
        @_root_.Module R M (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
          (@AddCommGroup.toAddCommMonoid M inst_2)]
      (ρ :
        @Representation R Γ M (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
          (@DivInvMonoid.toMonoid Γ (@Group.toDivInvMonoid Γ inst_1)) (@AddCommGroup.toAddCommMonoid M inst_2) inst_3)
      [inst_4 : TopologicalSpace Γ] (c : R) {x : Γ → M},
      @Membership.mem (Γ → M) (Set (Γ → M)) (@Set.instMembership (Γ → M))

          (@Set.ofPred (Γ → M) fun (z : Γ → M) ↦
            And (@IsLocallyConstant Γ M inst_4 z)
              (∀ (g h : Γ),
                @Eq M
                  (z
                    (@HMul.hMul Γ Γ Γ
                      (@instHMul Γ
                        (@MulOne.toMul Γ
                          (@MulOneClass.toMulOne Γ
                            (@Monoid.toMulOneClass Γ (@DivInvMonoid.toMonoid Γ (@Group.toDivInvMonoid Γ inst_1))))))
                      g h))
                  (@HAdd.hAdd M M M
                    (@instHAdd M
                      (@AddCommMagma.toAdd M
                        (@AddCommSemigroup.toAddCommMagma M
                          (@AddCommMonoid.toAddCommSemigroup M (@AddCommGroup.toAddCommMonoid M inst_2)))))
                    (z g)
                    (@DFunLike.coe
                      (@LinearMap R R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                        (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                        (@RingHom.id R
                          (@Semiring.toNonAssocSemiring R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))))
                        M M (@AddCommGroup.toAddCommMonoid M inst_2) (@AddCommGroup.toAddCommMonoid M inst_2) inst_3 inst_3)
                      M (fun (x : M) ↦ M)
                      (@LinearMap.instFunLike R R M M (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                        (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                        (@AddCommGroup.toAddCommMonoid M inst_2) (@AddCommGroup.toAddCommMonoid M inst_2) inst_3 inst_3
                        (@RingHom.id R
                          (@Semiring.toNonAssocSemiring R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst)))))
                      (@DFunLike.coe
                        (@Representation R Γ M (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                          (@DivInvMonoid.toMonoid Γ (@Group.toDivInvMonoid Γ inst_1))
                          (@AddCommGroup.toAddCommMonoid M inst_2) inst_3)
                        Γ
                        (fun (x : Γ) ↦
                          @LinearMap R R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                            (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                            (@RingHom.id R
                              (@Semiring.toNonAssocSemiring R
                                (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))))
                            M M (@AddCommGroup.toAddCommMonoid M inst_2) (@AddCommGroup.toAddCommMonoid M inst_2) inst_3
                            inst_3)
                        (@MonoidHom.instFunLike Γ
                          (@LinearMap R R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                            (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                            (@RingHom.id R
                              (@Semiring.toNonAssocSemiring R
                                (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))))
                            M M (@AddCommGroup.toAddCommMonoid M inst_2) (@AddCommGroup.toAddCommMonoid M inst_2) inst_3
                            inst_3)
                          (@MulOneClass.toMulOne Γ
                            (@Monoid.toMulOneClass Γ (@DivInvMonoid.toMonoid Γ (@Group.toDivInvMonoid Γ inst_1))))
                          (@MulOneClass.toMulOne
                            (@LinearMap R R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                              (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                              (@RingHom.id R
                                (@Semiring.toNonAssocSemiring R
                                  (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))))
                              M M (@AddCommGroup.toAddCommMonoid M inst_2) (@AddCommGroup.toAddCommMonoid M inst_2) inst_3
                              inst_3)

                            (@MulZeroOneClass.toMulOneClass
                              (@LinearMap R R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                                (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                                (@RingHom.id R
                                  (@Semiring.toNonAssocSemiring R
                                    (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))))
                                M M (@AddCommGroup.toAddCommMonoid M inst_2) (@AddCommGroup.toAddCommMonoid M inst_2) inst_3
                                inst_3)
                              (@instMulZeroOneClassOfSemiring
                                (@LinearMap R R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                                  (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                                  (@RingHom.id R
                                    (@Semiring.toNonAssocSemiring R
                                      (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))))
                                  M M (@AddCommGroup.toAddCommMonoid M inst_2) (@AddCommGroup.toAddCommMonoid M inst_2)
                                  inst_3 inst_3)
                                (@Module.End.instSemiring R M (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                                  (@AddCommGroup.toAddCommMonoid M inst_2) inst_3)))))
                        ρ g)
                      (z h)))))
          x →
        @Membership.mem (Γ → M) (Set (Γ → M)) (@Set.instMembership (Γ → M))
          (@Set.ofPred (Γ → M) fun (z : Γ → M) ↦
            And (@IsLocallyConstant Γ M inst_4 z)
              (∀ (g h : Γ),
                @Eq M
                  (z
                    (@HMul.hMul Γ Γ Γ
                      (@instHMul Γ
                        (@MulOne.toMul Γ
                          (@MulOneClass.toMulOne Γ
                            (@Monoid.toMulOneClass Γ (@DivInvMonoid.toMonoid Γ (@Group.toDivInvMonoid Γ inst_1))))))
                      g h))
                  (@HAdd.hAdd M M M
                    (@instHAdd M
                      (@AddCommMagma.toAdd M
                        (@AddCommSemigroup.toAddCommMagma M
                          (@AddCommMonoid.toAddCommSemigroup M (@AddCommGroup.toAddCommMonoid M inst_2)))))
                    (z g)
                    (@DFunLike.coe
                      (@LinearMap R R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                        (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                        (@RingHom.id R
                          (@Semiring.toNonAssocSemiring R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))))
                        M M (@AddCommGroup.toAddCommMonoid M inst_2) (@AddCommGroup.toAddCommMonoid M inst_2) inst_3 inst_3)
                      M (fun (x : M) ↦ M)
                      (@LinearMap.instFunLike R R M M (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                        (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                        (@AddCommGroup.toAddCommMonoid M inst_2) (@AddCommGroup.toAddCommMonoid M inst_2) inst_3 inst_3
                        (@RingHom.id R
                          (@Semiring.toNonAssocSemiring R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst)))))
                      (@DFunLike.coe
                        (@Representation R Γ M (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                          (@DivInvMonoid.toMonoid Γ (@Group.toDivInvMonoid Γ inst_1))
                          (@AddCommGroup.toAddCommMonoid M inst_2) inst_3)
                        Γ
                        (fun (x : Γ) ↦
                          @LinearMap R R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                            (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                            (@RingHom.id R

                              (@Semiring.toNonAssocSemiring R
                                (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))))
                            M M (@AddCommGroup.toAddCommMonoid M inst_2) (@AddCommGroup.toAddCommMonoid M inst_2) inst_3
                            inst_3)
                        (@MonoidHom.instFunLike Γ
                          (@LinearMap R R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                            (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                            (@RingHom.id R
                              (@Semiring.toNonAssocSemiring R
                                (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))))
                            M M (@AddCommGroup.toAddCommMonoid M inst_2) (@AddCommGroup.toAddCommMonoid M inst_2) inst_3
                            inst_3)
                          (@MulOneClass.toMulOne Γ
                            (@Monoid.toMulOneClass Γ (@DivInvMonoid.toMonoid Γ (@Group.toDivInvMonoid Γ inst_1))))
                          (@MulOneClass.toMulOne
                            (@LinearMap R R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                              (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                              (@RingHom.id R
                                (@Semiring.toNonAssocSemiring R
                                  (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))))
                              M M (@AddCommGroup.toAddCommMonoid M inst_2) (@AddCommGroup.toAddCommMonoid M inst_2) inst_3
                              inst_3)
                            (@MulZeroOneClass.toMulOneClass
                              (@LinearMap R R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                                (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                                (@RingHom.id R
                                  (@Semiring.toNonAssocSemiring R
                                    (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))))
                                M M (@AddCommGroup.toAddCommMonoid M inst_2) (@AddCommGroup.toAddCommMonoid M inst_2) inst_3
                                inst_3)
                              (@instMulZeroOneClassOfSemiring
                                (@LinearMap R R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                                  (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                                  (@RingHom.id R
                                    (@Semiring.toNonAssocSemiring R
                                      (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))))
                                  M M (@AddCommGroup.toAddCommMonoid M inst_2) (@AddCommGroup.toAddCommMonoid M inst_2)
                                  inst_3 inst_3)
                                (@Module.End.instSemiring R M (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                                  (@AddCommGroup.toAddCommMonoid M inst_2) inst_3)))))
                        ρ g)
                      (z h)))))
          (@HSMul.hSMul R (Γ → M) (Γ → M)
            (@instHSMul R (Γ → M)
              (@SMulZeroClass.toSMul R (Γ → M)
                (@AddZero.toZero (Γ → M)
                  (@AddZeroClass.toAddZero (Γ → M)
                    (@AddMonoid.toAddZeroClass (Γ → M)
                      (@AddCommMonoid.toAddMonoid (Γ → M)
                        (@Pi.addCommMonoid Γ (fun (a : Γ) ↦ M) fun (i : Γ) ↦ @AddCommGroup.toAddCommMonoid M inst_2)))))
                (@DistribSMul.toSMulZeroClass R (Γ → M)
                  (@AddMonoid.toAddZeroClass (Γ → M)
                    (@AddCommMonoid.toAddMonoid (Γ → M)
                      (@Pi.addCommMonoid Γ (fun (a : Γ) ↦ M) fun (i : Γ) ↦ @AddCommGroup.toAddCommMonoid M inst_2)))
                  (@DistribMulAction.toDistribSMul R (Γ → M)
                    (@Semiring.toMonoid R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst)))
                    (@AddCommMonoid.toAddMonoid (Γ → M)
                      (@Pi.addCommMonoid Γ (fun (a : Γ) ↦ M) fun (i : Γ) ↦ @AddCommGroup.toAddCommMonoid M inst_2))
                    (@Module.toDistribMulAction R (Γ → M) (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                      (@Pi.addCommMonoid Γ (fun (a : Γ) ↦ M) fun (i : Γ) ↦ @AddCommGroup.toAddCommMonoid M inst_2)

                      (@Pi.Function.module Γ R M (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                        (@AddCommGroup.toAddCommMonoid M inst_2) inst_3))))))
            c x) := by
  exact fun ρ _ c _ hx ↦ ⟨hx.1.comp (fun m ↦ c • m), fun g h ↦ by
    simp only [Pi.smul_apply, hx.2 g h, map_smul, smul_add]⟩
noncomputable def UpperTheory.Reformulated.B.RootEquality.Zl :
    {R Γ M : Type} →
      [inst : CommRing R] →
        [inst_1 : Group Γ] →
          [inst_2 : AddCommGroup M] →
            [inst_3 :
                @_root_.Module R M (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                  (@AddCommGroup.toAddCommMonoid M inst_2)] →
              @Representation R Γ M (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                  (@DivInvMonoid.toMonoid Γ (@Group.toDivInvMonoid Γ inst_1)) (@AddCommGroup.toAddCommMonoid M inst_2)
                  inst_3 →
                [TopologicalSpace Γ] →
                  @Submodule R (Γ → M) (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                    (@Pi.addCommMonoid Γ (fun (a : Γ) ↦ M) fun (i : Γ) ↦ @AddCommGroup.toAddCommMonoid M inst_2)
                    (@Pi.Function.module Γ R M (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                      (@AddCommGroup.toAddCommMonoid M inst_2) inst_3) :=
    fun {R Γ M : Type} [inst : CommRing R] [inst_1 : Group Γ] [inst_2 : AddCommGroup M]
        [inst_3 :
          @_root_.Module R M (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
            (@AddCommGroup.toAddCommMonoid M inst_2)]
        (ρ :
          @Representation R Γ M (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
            (@DivInvMonoid.toMonoid Γ (@Group.toDivInvMonoid Γ inst_1)) (@AddCommGroup.toAddCommMonoid M inst_2) inst_3)
        [inst_4 : TopologicalSpace Γ] ↦
      @Submodule.mk R (Γ → M) (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
        (@Pi.addCommMonoid Γ (fun (a : Γ) ↦ M) fun (i : Γ) ↦ @AddCommGroup.toAddCommMonoid M inst_2)
        (@Pi.Function.module Γ R M (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
          (@AddCommGroup.toAddCommMonoid M inst_2) inst_3)
        (@AddSubmonoid.mk (Γ → M)
          (@AddMonoid.toAddZeroClass (Γ → M)
            (@AddCommMonoid.toAddMonoid (Γ → M)
              (@Pi.addCommMonoid Γ (fun (a : Γ) ↦ M) fun (i : Γ) ↦ @AddCommGroup.toAddCommMonoid M inst_2)))
          (@AddSubsemigroup.mk (Γ → M)
            (@AddZero.toAdd (Γ → M)
              (@AddZeroClass.toAddZero (Γ → M)
                (@AddMonoid.toAddZeroClass (Γ → M)
                  (@AddCommMonoid.toAddMonoid (Γ → M)
                    (@Pi.addCommMonoid Γ (fun (a : Γ) ↦ M) fun (i : Γ) ↦ @AddCommGroup.toAddCommMonoid M inst_2)))))
            (@Set.ofPred (Γ → M) fun (z : Γ → M) ↦
              And (@IsLocallyConstant Γ M inst_4 z)
                (∀ (g h : Γ),
                  @Eq M
                    (z
                      (@HMul.hMul Γ Γ Γ
                        (@instHMul Γ
                          (@MulOne.toMul Γ
                            (@MulOneClass.toMulOne Γ
                              (@Monoid.toMulOneClass Γ (@DivInvMonoid.toMonoid Γ (@Group.toDivInvMonoid Γ inst_1))))))
                        g h))
                    (@HAdd.hAdd M M M
                      (@instHAdd M
                        (@AddCommMagma.toAdd M
                          (@AddCommSemigroup.toAddCommMagma M
                            (@AddCommMonoid.toAddCommSemigroup M (@AddCommGroup.toAddCommMonoid M inst_2)))))
                      (z g)

                      (@DFunLike.coe
                        (@LinearMap R R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                          (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                          (@RingHom.id R
                            (@Semiring.toNonAssocSemiring R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))))
                          M M (@AddCommGroup.toAddCommMonoid M inst_2) (@AddCommGroup.toAddCommMonoid M inst_2) inst_3
                          inst_3)
                        M (fun (x : M) ↦ M)
                        (@LinearMap.instFunLike R R M M (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                          (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                          (@AddCommGroup.toAddCommMonoid M inst_2) (@AddCommGroup.toAddCommMonoid M inst_2) inst_3 inst_3
                          (@RingHom.id R
                            (@Semiring.toNonAssocSemiring R
                              (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst)))))
                        (@DFunLike.coe
                          (@Representation R Γ M (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                            (@DivInvMonoid.toMonoid Γ (@Group.toDivInvMonoid Γ inst_1))
                            (@AddCommGroup.toAddCommMonoid M inst_2) inst_3)
                          Γ
                          (fun (x : Γ) ↦
                            @LinearMap R R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                              (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                              (@RingHom.id R
                                (@Semiring.toNonAssocSemiring R
                                  (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))))
                              M M (@AddCommGroup.toAddCommMonoid M inst_2) (@AddCommGroup.toAddCommMonoid M inst_2) inst_3
                              inst_3)
                          (@MonoidHom.instFunLike Γ
                            (@LinearMap R R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                              (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                              (@RingHom.id R
                                (@Semiring.toNonAssocSemiring R
                                  (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))))
                              M M (@AddCommGroup.toAddCommMonoid M inst_2) (@AddCommGroup.toAddCommMonoid M inst_2) inst_3
                              inst_3)
                            (@MulOneClass.toMulOne Γ
                              (@Monoid.toMulOneClass Γ (@DivInvMonoid.toMonoid Γ (@Group.toDivInvMonoid Γ inst_1))))
                            (@MulOneClass.toMulOne
                              (@LinearMap R R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                                (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                                (@RingHom.id R
                                  (@Semiring.toNonAssocSemiring R
                                    (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))))
                                M M (@AddCommGroup.toAddCommMonoid M inst_2) (@AddCommGroup.toAddCommMonoid M inst_2) inst_3
                                inst_3)
                              (@MulZeroOneClass.toMulOneClass
                                (@LinearMap R R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                                  (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                                  (@RingHom.id R
                                    (@Semiring.toNonAssocSemiring R
                                      (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))))
                                  M M (@AddCommGroup.toAddCommMonoid M inst_2) (@AddCommGroup.toAddCommMonoid M inst_2)
                                  inst_3 inst_3)
                                (@instMulZeroOneClassOfSemiring
                                  (@LinearMap R R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                                    (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                                    (@RingHom.id R
                                      (@Semiring.toNonAssocSemiring R
                                        (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))))
                                    M M (@AddCommGroup.toAddCommMonoid M inst_2) (@AddCommGroup.toAddCommMonoid M inst_2)

                                    inst_3 inst_3)
                                  (@Module.End.instSemiring R M
                                    (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                                    (@AddCommGroup.toAddCommMonoid M inst_2) inst_3)))))
                          ρ g)
                        (z h)))))
            (@UpperTheory.Reformulated.B.RootEquality.aux5 R Γ M inst inst_1 inst_2 inst_3 ρ inst_4))
          (@UpperTheory.Reformulated.B.RootEquality.aux6 R Γ M inst inst_1 inst_2 inst_3 ρ inst_4))
        (@UpperTheory.Reformulated.B.RootEquality.aux7 R Γ M inst inst_1 inst_2 inst_3 ρ inst_4)
noncomputable def UpperTheory.Reformulated.B.RootEquality.UnrCount :
    Nat → (D : Type) → [inst : Group D] → [TopologicalSpace D] → @Subgroup D inst → Prop :=
    fun (l : Nat) (D : Type) [inst : Group D] [inst_1 : TopologicalSpace D] (J : @Subgroup D inst) ↦
      ∀ (R M : Type) [inst_2 : CommRing R] [inst_3 : AddCommGroup M]
        [inst_4 :
          @_root_.Module R M (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst_2))
            (@AddCommGroup.toAddCommMonoid M inst_3)]
        [Finite M]
        (ρ :
          @Representation R D M (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst_2))
            (@DivInvMonoid.toMonoid D (@Group.toDivInvMonoid D inst)) (@AddCommGroup.toAddCommMonoid M inst_3) inst_4),
        @UpperTheory.Reformulated.B.RootEquality.LC R D M inst_2 inst inst_3 inst_4 ρ inst_1 →
          (∀ (m : M),
              @Eq M
                (@HSMul.hSMul Nat M M
                  (@instHSMul Nat M
                    (@NSMul.toSMul M
                      (@AddMonoid.toNSMul M
                        (@SubNegMonoid.toAddMonoid M (@AddGroup.toSubNegMonoid M (@AddCommGroup.toAddGroup M inst_3))))))
                  l m)
                (@OfNat.ofNat M (nat_lit 0)
                  (@Zero.toOfNat0 M
                    (@NegZeroClass.toZero M
                      (@SubNegZeroMonoid.toNegZeroClass M
                        (@SubtractionMonoid.toSubNegZeroMonoid M
                          (@SubtractionCommMonoid.toSubtractionMonoid M
                            (@AddCommGroup.toDivisionAddCommMonoid M inst_3)))))))) →
            (∀ (g : D),
                @Membership.mem D (@Subgroup D inst)
                    (@SetLike.instMembership (@Subgroup D inst) D (@Subgroup.instSetLike D inst)) J g →
                  @Eq
                    (@LinearMap R R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst_2))
                      (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst_2))
                      (@RingHom.id R
                        (@Semiring.toNonAssocSemiring R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst_2))))
                      M M (@AddCommGroup.toAddCommMonoid M inst_3) (@AddCommGroup.toAddCommMonoid M inst_3) inst_4 inst_4)
                    (@DFunLike.coe
                      (@Representation R D M (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst_2))
                        (@DivInvMonoid.toMonoid D (@Group.toDivInvMonoid D inst)) (@AddCommGroup.toAddCommMonoid M inst_3)
                        inst_4)
                      D
                      (fun (x : D) ↦
                        @LinearMap R R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst_2))
                          (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst_2))
                          (@RingHom.id R
                            (@Semiring.toNonAssocSemiring R
                              (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst_2))))
                          M M (@AddCommGroup.toAddCommMonoid M inst_3) (@AddCommGroup.toAddCommMonoid M inst_3) inst_4
                          inst_4)
                      (@MonoidHom.instFunLike D

                        (@LinearMap R R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst_2))
                          (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst_2))
                          (@RingHom.id R
                            (@Semiring.toNonAssocSemiring R
                              (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst_2))))
                          M M (@AddCommGroup.toAddCommMonoid M inst_3) (@AddCommGroup.toAddCommMonoid M inst_3) inst_4
                          inst_4)
                        (@MulOneClass.toMulOne D
                          (@Monoid.toMulOneClass D (@DivInvMonoid.toMonoid D (@Group.toDivInvMonoid D inst))))
                        (@MulOneClass.toMulOne
                          (@LinearMap R R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst_2))
                            (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst_2))
                            (@RingHom.id R
                              (@Semiring.toNonAssocSemiring R
                                (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst_2))))
                            M M (@AddCommGroup.toAddCommMonoid M inst_3) (@AddCommGroup.toAddCommMonoid M inst_3) inst_4
                            inst_4)
                          (@MulZeroOneClass.toMulOneClass
                            (@LinearMap R R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst_2))
                              (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst_2))
                              (@RingHom.id R
                                (@Semiring.toNonAssocSemiring R
                                  (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst_2))))
                              M M (@AddCommGroup.toAddCommMonoid M inst_3) (@AddCommGroup.toAddCommMonoid M inst_3) inst_4
                              inst_4)
                            (@instMulZeroOneClassOfSemiring
                              (@LinearMap R R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst_2))
                                (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst_2))
                                (@RingHom.id R
                                  (@Semiring.toNonAssocSemiring R
                                    (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst_2))))
                                M M (@AddCommGroup.toAddCommMonoid M inst_3) (@AddCommGroup.toAddCommMonoid M inst_3) inst_4
                                inst_4)
                              (@Module.End.instSemiring R M (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst_2))
                                (@AddCommGroup.toAddCommMonoid M inst_3) inst_4)))))
                      ρ g)
                    (@OfNat.ofNat
                      (@LinearMap R R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst_2))
                        (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst_2))
                        (@RingHom.id R
                          (@Semiring.toNonAssocSemiring R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst_2))))
                        M M (@AddCommGroup.toAddCommMonoid M inst_3) (@AddCommGroup.toAddCommMonoid M inst_3) inst_4 inst_4)
                      (nat_lit 1)
                      (@One.toOfNat1
                        (@LinearMap R R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst_2))
                          (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst_2))
                          (@RingHom.id R
                            (@Semiring.toNonAssocSemiring R
                              (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst_2))))
                          M M (@AddCommGroup.toAddCommMonoid M inst_3) (@AddCommGroup.toAddCommMonoid M inst_3) inst_4
                          inst_4)
                        (@Module.End.instOne R M (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst_2))
                          (@AddCommGroup.toAddCommMonoid M inst_3) inst_4)))) →
              And
                (@Set.Finite (D → M)
                  (@Set.ofPred (D → M) fun (z : D → M) ↦
                    And
                      (@Membership.mem (D → M)
                        (@Submodule R (D → M) (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst_2))
                          (@Pi.addCommMonoid D (fun (a : D) ↦ M) fun (i : D) ↦ @AddCommGroup.toAddCommMonoid M inst_3)

                          (@Pi.Function.module D R M (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst_2))
                            (@AddCommGroup.toAddCommMonoid M inst_3) inst_4))
                        (@SetLike.instMembership
                          (@Submodule R (D → M) (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst_2))
                            (@Pi.addCommMonoid D (fun (a : D) ↦ M) fun (i : D) ↦ @AddCommGroup.toAddCommMonoid M inst_3)
                            (@Pi.Function.module D R M (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst_2))
                              (@AddCommGroup.toAddCommMonoid M inst_3) inst_4))
                          (D → M)
                          (@Submodule.setLike R (D → M) (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst_2))
                            (@Pi.addCommMonoid D (fun (a : D) ↦ M) fun (i : D) ↦ @AddCommGroup.toAddCommMonoid M inst_3)
                            (@Pi.Function.module D R M (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst_2))
                              (@AddCommGroup.toAddCommMonoid M inst_3) inst_4)))
                        (@UpperTheory.Reformulated.B.RootEquality.Zl R D M inst_2 inst inst_3 inst_4 ρ inst_1) z)
                      (∀ (g : D),
                        @Membership.mem D (@Subgroup D inst)
                            (@SetLike.instMembership (@Subgroup D inst) D (@Subgroup.instSetLike D inst)) J g →
                          @Eq M (z g)
                            (@OfNat.ofNat M (nat_lit 0)
                              (@Zero.toOfNat0 M
                                (@NegZeroClass.toZero M
                                  (@SubNegZeroMonoid.toNegZeroClass M
                                    (@SubtractionMonoid.toSubNegZeroMonoid M
                                      (@SubtractionCommMonoid.toSubtractionMonoid M
                                        (@AddCommGroup.toDivisionAddCommMonoid M inst_3))))))))))
                (@Eq Nat
                  (@Set.ncard (D → M)
                    (@Set.ofPred (D → M) fun (z : D → M) ↦
                      And
                        (@Membership.mem (D → M)
                          (@Submodule R (D → M) (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst_2))
                            (@Pi.addCommMonoid D (fun (a : D) ↦ M) fun (i : D) ↦ @AddCommGroup.toAddCommMonoid M inst_3)
                            (@Pi.Function.module D R M (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst_2))
                              (@AddCommGroup.toAddCommMonoid M inst_3) inst_4))
                          (@SetLike.instMembership
                            (@Submodule R (D → M) (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst_2))
                              (@Pi.addCommMonoid D (fun (a : D) ↦ M) fun (i : D) ↦ @AddCommGroup.toAddCommMonoid M inst_3)
                              (@Pi.Function.module D R M (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst_2))
                                (@AddCommGroup.toAddCommMonoid M inst_3) inst_4))
                            (D → M)
                            (@Submodule.setLike R (D → M) (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst_2))
                              (@Pi.addCommMonoid D (fun (a : D) ↦ M) fun (i : D) ↦ @AddCommGroup.toAddCommMonoid M inst_3)
                              (@Pi.Function.module D R M (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst_2))
                                (@AddCommGroup.toAddCommMonoid M inst_3) inst_4)))
                          (@UpperTheory.Reformulated.B.RootEquality.Zl R D M inst_2 inst inst_3 inst_4 ρ inst_1) z)
                        (∀ (g : D),
                          @Membership.mem D (@Subgroup D inst)
                              (@SetLike.instMembership (@Subgroup D inst) D (@Subgroup.instSetLike D inst)) J g →
                            @Eq M (z g)
                              (@OfNat.ofNat M (nat_lit 0)
                                (@Zero.toOfNat0 M
                                  (@NegZeroClass.toZero M
                                    (@SubNegZeroMonoid.toNegZeroClass M
                                      (@SubtractionMonoid.toSubNegZeroMonoid M
                                        (@SubtractionCommMonoid.toSubtractionMonoid M
                                          (@AddCommGroup.toDivisionAddCommMonoid M inst_3))))))))))
                  (Nat.card M))
noncomputable def UpperTheory.Reformulated.B.RootEquality.Inertia.{u_1, u_2} :
    {F : Type u_1} →
      {Ω : Type u_2} →

        [inst : Field F] →
          [inst_1 : Field Ω] →
            [inst_2 :
                @Algebra F Ω (@Semifield.toCommSemiring F (@Field.toSemifield F inst))
                  (@DivisionSemiring.toSemiring Ω (@Semifield.toDivisionSemiring Ω (@Field.toSemifield Ω inst_1)))] →
              @ValuationSubring Ω inst_1 → Set (@UpperTheory.Reformulated.B.RootEquality.G F Ω inst inst_1 inst_2) :=
    fun {F : Type u_1} {Ω : Type u_2} [inst : Field F] [inst_1 : Field Ω]
        [inst_2 :
          @Algebra F Ω (@Semifield.toCommSemiring F (@Field.toSemifield F inst))
            (@DivisionSemiring.toSemiring Ω (@Semifield.toDivisionSemiring Ω (@Field.toSemifield Ω inst_1)))]
        (A : @ValuationSubring Ω inst_1) ↦
      @Set.ofPred (@UpperTheory.Reformulated.B.RootEquality.G F Ω inst inst_1 inst_2) fun (σ : @UpperTheory.Reformulated.B.RootEquality.G F Ω inst inst_1 inst_2) ↦
        And
          (@Membership.mem (@UpperTheory.Reformulated.B.RootEquality.G F Ω inst inst_1 inst_2)
            (@Subgroup
              (@AlgEquiv F Ω Ω (@Semifield.toCommSemiring F (@Field.toSemifield F inst))
                (@DivisionSemiring.toSemiring Ω (@Semifield.toDivisionSemiring Ω (@Field.toSemifield Ω inst_1)))
                (@DivisionSemiring.toSemiring Ω (@Semifield.toDivisionSemiring Ω (@Field.toSemifield Ω inst_1))) inst_2
                inst_2)
              (@AlgEquiv.aut F Ω (@Semifield.toCommSemiring F (@Field.toSemifield F inst))
                (@DivisionSemiring.toSemiring Ω (@Semifield.toDivisionSemiring Ω (@Field.toSemifield Ω inst_1))) inst_2))
            (@SetLike.instMembership
              (@Subgroup
                (@AlgEquiv F Ω Ω (@Semifield.toCommSemiring F (@Field.toSemifield F inst))
                  (@DivisionSemiring.toSemiring Ω (@Semifield.toDivisionSemiring Ω (@Field.toSemifield Ω inst_1)))
                  (@DivisionSemiring.toSemiring Ω (@Semifield.toDivisionSemiring Ω (@Field.toSemifield Ω inst_1))) inst_2
                  inst_2)
                (@AlgEquiv.aut F Ω (@Semifield.toCommSemiring F (@Field.toSemifield F inst))
                  (@DivisionSemiring.toSemiring Ω (@Semifield.toDivisionSemiring Ω (@Field.toSemifield Ω inst_1))) inst_2))
              (@AlgEquiv F Ω Ω (@Semifield.toCommSemiring F (@Field.toSemifield F inst))
                (@DivisionSemiring.toSemiring Ω (@Semifield.toDivisionSemiring Ω (@Field.toSemifield Ω inst_1)))
                (@DivisionSemiring.toSemiring Ω (@Semifield.toDivisionSemiring Ω (@Field.toSemifield Ω inst_1))) inst_2
                inst_2)
              (@Subgroup.instSetLike
                (@AlgEquiv F Ω Ω (@Semifield.toCommSemiring F (@Field.toSemifield F inst))
                  (@DivisionSemiring.toSemiring Ω (@Semifield.toDivisionSemiring Ω (@Field.toSemifield Ω inst_1)))
                  (@DivisionSemiring.toSemiring Ω (@Semifield.toDivisionSemiring Ω (@Field.toSemifield Ω inst_1))) inst_2
                  inst_2)
                (@AlgEquiv.aut F Ω (@Semifield.toCommSemiring F (@Field.toSemifield F inst))
                  (@DivisionSemiring.toSemiring Ω (@Semifield.toDivisionSemiring Ω (@Field.toSemifield Ω inst_1))) inst_2)))
            (@ValuationSubring.decompositionSubgroup F Ω inst inst_1 inst_2 A) σ)
          (∀ (x : Ω),
            @LE.le (@ValuationSubring.ValueGroup Ω inst_1 A)
                (@Preorder.toLE (@ValuationSubring.ValueGroup Ω inst_1 A)
                  (@PartialOrder.toPreorder (@ValuationSubring.ValueGroup Ω inst_1 A)
                    (@SemilatticeInf.toPartialOrder (@ValuationSubring.ValueGroup Ω inst_1 A)
                      (@Lattice.toSemilatticeInf (@ValuationSubring.ValueGroup Ω inst_1 A)
                        (@DistribLattice.toLattice (@ValuationSubring.ValueGroup Ω inst_1 A)
                          (@instDistribLatticeOfLinearOrder (@ValuationSubring.ValueGroup Ω inst_1 A)
                            (@LinearOrderedCommMonoidWithZero.toLinearOrder (@ValuationSubring.ValueGroup Ω inst_1 A)
                              (@LinearOrderedCommGroupWithZero.toLinearOrderedCommMonoidWithZero
                                (@ValuationSubring.ValueGroup Ω inst_1 A)
                                (@ValuationSubring.instLinearOrderedCommGroupWithZeroValueGroup Ω inst_1 A)))))))))
                (@DFunLike.coe
                  (@Valuation Ω (@ValuationSubring.ValueGroup Ω inst_1 A)
                    (@LinearOrderedCommGroupWithZero.toLinearOrderedCommMonoidWithZero
                      (@ValuationSubring.ValueGroup Ω inst_1 A)
                      (@ValuationSubring.instLinearOrderedCommGroupWithZeroValueGroup Ω inst_1 A))
                    (@DivisionRing.toRing Ω (@Field.toDivisionRing Ω inst_1)))
                  Ω (fun (x : Ω) ↦ @ValuationSubring.ValueGroup Ω inst_1 A)

                  (@Valuation.instFunLike Ω (@ValuationSubring.ValueGroup Ω inst_1 A)
                    (@DivisionRing.toRing Ω (@Field.toDivisionRing Ω inst_1))
                    (@LinearOrderedCommGroupWithZero.toLinearOrderedCommMonoidWithZero
                      (@ValuationSubring.ValueGroup Ω inst_1 A)
                      (@ValuationSubring.instLinearOrderedCommGroupWithZeroValueGroup Ω inst_1 A)))
                  (@ValuationSubring.valuation Ω inst_1 A) x)
                (@OfNat.ofNat (@ValuationSubring.ValueGroup Ω inst_1 A) (nat_lit 1)
                  (@One.toOfNat1 (@ValuationSubring.ValueGroup Ω inst_1 A)
                    (@InvOneClass.toOne (@ValuationSubring.ValueGroup Ω inst_1 A)
                      (@DivInvOneMonoid.toInvOneClass (@ValuationSubring.ValueGroup Ω inst_1 A)
                        (@DivisionMonoid.toDivInvOneMonoid (@ValuationSubring.ValueGroup Ω inst_1 A)
                          (@DivisionCommMonoid.toDivisionMonoid (@ValuationSubring.ValueGroup Ω inst_1 A)
                            (@CommGroupWithZero.toDivisionCommMonoid (@ValuationSubring.ValueGroup Ω inst_1 A)
                              (@LinearOrderedCommGroupWithZero.toCommGroupWithZero (@ValuationSubring.ValueGroup Ω inst_1 A)
                                (@ValuationSubring.instLinearOrderedCommGroupWithZeroValueGroup Ω inst_1 A))))))))) →
              @LT.lt (@ValuationSubring.ValueGroup Ω inst_1 A)
                (@Preorder.toLT (@ValuationSubring.ValueGroup Ω inst_1 A)
                  (@PartialOrder.toPreorder (@ValuationSubring.ValueGroup Ω inst_1 A)
                    (@SemilatticeInf.toPartialOrder (@ValuationSubring.ValueGroup Ω inst_1 A)
                      (@Lattice.toSemilatticeInf (@ValuationSubring.ValueGroup Ω inst_1 A)
                        (@DistribLattice.toLattice (@ValuationSubring.ValueGroup Ω inst_1 A)
                          (@instDistribLatticeOfLinearOrder (@ValuationSubring.ValueGroup Ω inst_1 A)
                            (@LinearOrderedCommMonoidWithZero.toLinearOrder (@ValuationSubring.ValueGroup Ω inst_1 A)
                              (@LinearOrderedCommGroupWithZero.toLinearOrderedCommMonoidWithZero
                                (@ValuationSubring.ValueGroup Ω inst_1 A)
                                (@ValuationSubring.instLinearOrderedCommGroupWithZeroValueGroup Ω inst_1 A)))))))))
                (@DFunLike.coe
                  (@Valuation Ω (@ValuationSubring.ValueGroup Ω inst_1 A)
                    (@LinearOrderedCommGroupWithZero.toLinearOrderedCommMonoidWithZero
                      (@ValuationSubring.ValueGroup Ω inst_1 A)
                      (@ValuationSubring.instLinearOrderedCommGroupWithZeroValueGroup Ω inst_1 A))
                    (@DivisionRing.toRing Ω (@Field.toDivisionRing Ω inst_1)))
                  Ω (fun (x : Ω) ↦ @ValuationSubring.ValueGroup Ω inst_1 A)
                  (@Valuation.instFunLike Ω (@ValuationSubring.ValueGroup Ω inst_1 A)
                    (@DivisionRing.toRing Ω (@Field.toDivisionRing Ω inst_1))
                    (@LinearOrderedCommGroupWithZero.toLinearOrderedCommMonoidWithZero
                      (@ValuationSubring.ValueGroup Ω inst_1 A)
                      (@ValuationSubring.instLinearOrderedCommGroupWithZeroValueGroup Ω inst_1 A)))
                  (@ValuationSubring.valuation Ω inst_1 A)
                  (@HSub.hSub Ω Ω Ω
                    (@instHSub Ω
                      (@SubNegMonoid.toSub Ω
                        (@AddGroup.toSubNegMonoid Ω
                          (@AddGroupWithOne.toAddGroup Ω
                            (@Ring.toAddGroupWithOne Ω (@DivisionRing.toRing Ω (@Field.toDivisionRing Ω inst_1)))))))
                    (@DFunLike.coe (@UpperTheory.Reformulated.B.RootEquality.G F Ω inst inst_1 inst_2) Ω (fun (x : Ω) ↦ Ω)
                      (@AlgEquiv.instFunLike F Ω Ω (@Semifield.toCommSemiring F (@Field.toSemifield F inst))
                        (@DivisionSemiring.toSemiring Ω (@Semifield.toDivisionSemiring Ω (@Field.toSemifield Ω inst_1)))
                        (@DivisionSemiring.toSemiring Ω (@Semifield.toDivisionSemiring Ω (@Field.toSemifield Ω inst_1)))
                        inst_2 inst_2)
                      σ x)
                    x))
                (@OfNat.ofNat (@ValuationSubring.ValueGroup Ω inst_1 A) (nat_lit 1)
                  (@One.toOfNat1 (@ValuationSubring.ValueGroup Ω inst_1 A)
                    (@InvOneClass.toOne (@ValuationSubring.ValueGroup Ω inst_1 A)
                      (@DivInvOneMonoid.toInvOneClass (@ValuationSubring.ValueGroup Ω inst_1 A)
                        (@DivisionMonoid.toDivInvOneMonoid (@ValuationSubring.ValueGroup Ω inst_1 A)
                          (@DivisionCommMonoid.toDivisionMonoid (@ValuationSubring.ValueGroup Ω inst_1 A)
                            (@CommGroupWithZero.toDivisionCommMonoid (@ValuationSubring.ValueGroup Ω inst_1 A)
                              (@LinearOrderedCommGroupWithZero.toCommGroupWithZero (@ValuationSubring.ValueGroup Ω inst_1 A)

                                (@ValuationSubring.instLinearOrderedCommGroupWithZeroValueGroup Ω inst_1 A))))))))))
private theorem UpperTheory.Reformulated.B.RootEquality.p2mPrivateOriginal_aux11.{u_1, u_2} :
    ∀ {F : Type u_1} {Ω : Type u_2} [inst : Field F] [@NumberField F inst] [inst_2 : Field Ω]
      [inst_3 :
        @Algebra F Ω (@Semifield.toCommSemiring F (@Field.toSemifield F inst))
          (@DivisionSemiring.toSemiring Ω (@Semifield.toDivisionSemiring Ω (@Field.toSemifield Ω inst_2)))]
      (A : @ValuationSubring Ω inst_2) {σ τ : @UpperTheory.Reformulated.B.RootEquality.G F Ω inst inst_2 inst_3},
      @Membership.mem (@UpperTheory.Reformulated.B.RootEquality.G F Ω inst inst_2 inst_3) (Set (@UpperTheory.Reformulated.B.RootEquality.G F Ω inst inst_2 inst_3))
          (@Set.instMembership (@UpperTheory.Reformulated.B.RootEquality.G F Ω inst inst_2 inst_3))
          (@UpperTheory.Reformulated.B.RootEquality.Inertia F Ω inst inst_2 inst_3 A) σ →
        @Membership.mem (@UpperTheory.Reformulated.B.RootEquality.G F Ω inst inst_2 inst_3) (Set (@UpperTheory.Reformulated.B.RootEquality.G F Ω inst inst_2 inst_3))
            (@Set.instMembership (@UpperTheory.Reformulated.B.RootEquality.G F Ω inst inst_2 inst_3))
            (@UpperTheory.Reformulated.B.RootEquality.Inertia F Ω inst inst_2 inst_3 A) τ →
          @Membership.mem (@UpperTheory.Reformulated.B.RootEquality.G F Ω inst inst_2 inst_3) (Set (@UpperTheory.Reformulated.B.RootEquality.G F Ω inst inst_2 inst_3))
            (@Set.instMembership (@UpperTheory.Reformulated.B.RootEquality.G F Ω inst inst_2 inst_3))
            (@UpperTheory.Reformulated.B.RootEquality.Inertia F Ω inst inst_2 inst_3 A)
            (@HMul.hMul (@UpperTheory.Reformulated.B.RootEquality.G F Ω inst inst_2 inst_3) (@UpperTheory.Reformulated.B.RootEquality.G F Ω inst inst_2 inst_3)
              (@UpperTheory.Reformulated.B.RootEquality.G F Ω inst inst_2 inst_3)
              (@instHMul (@UpperTheory.Reformulated.B.RootEquality.G F Ω inst inst_2 inst_3)
                (@MulOne.toMul (@UpperTheory.Reformulated.B.RootEquality.G F Ω inst inst_2 inst_3)
                  (@MulOneClass.toMulOne (@UpperTheory.Reformulated.B.RootEquality.G F Ω inst inst_2 inst_3)
                    (@Monoid.toMulOneClass (@UpperTheory.Reformulated.B.RootEquality.G F Ω inst inst_2 inst_3)
                      (@DivInvMonoid.toMonoid (@UpperTheory.Reformulated.B.RootEquality.G F Ω inst inst_2 inst_3)
                        (@Group.toDivInvMonoid (@UpperTheory.Reformulated.B.RootEquality.G F Ω inst inst_2 inst_3)
                          (@AlgEquiv.aut F Ω (@Semifield.toCommSemiring F (@Field.toSemifield F inst))
                            (@DivisionSemiring.toSemiring Ω (@Semifield.toDivisionSemiring Ω (@Field.toSemifield Ω inst_2)))
                            inst_3)))))))
              σ τ) := by
  intro F Ω _ _ _ _ A σ τ hσ hτ
  refine ⟨mul_mem hσ.1 hτ.1, fun x hx ↦ ?_⟩
  have h1 := hτ.2 x hx
  have h2 : A.valuation (τ x) ≤ 1 := by
    have : τ x = (τ x - x) + x := by ring
    rw [this]
    exact Valuation.map_add_le _ h1.le hx
  have h3 := hσ.2 _ h2
  have : (σ * τ) x - x = (σ (τ x) - τ x) + (τ x - x) := by
    rw [AlgEquiv.mul_apply]; ring
  rw [this]
  exact Valuation.map_add_lt _ h3 h1

private theorem UpperTheory.Reformulated.B.RootEquality.p2mPrivateOriginal_aux12.{u_1, u_2} :
    ∀ {F : Type u_2} {Ω : Type u_1} [inst : Field F] [inst_1 : Field Ω]
      [inst_2 :
        @Algebra F Ω (@Semifield.toCommSemiring F (@Field.toSemifield F inst))
          (@DivisionSemiring.toSemiring Ω (@Semifield.toDivisionSemiring Ω (@Field.toSemifield Ω inst_1)))]
      (A : @ValuationSubring Ω inst_1),
      And
        (@Membership.mem (@UpperTheory.Reformulated.B.RootEquality.G F Ω inst inst_1 inst_2)
          (@Subgroup
            (@AlgEquiv F Ω Ω (@Semifield.toCommSemiring F (@Field.toSemifield F inst))
              (@DivisionSemiring.toSemiring Ω (@Semifield.toDivisionSemiring Ω (@Field.toSemifield Ω inst_1)))
              (@DivisionSemiring.toSemiring Ω (@Semifield.toDivisionSemiring Ω (@Field.toSemifield Ω inst_1))) inst_2
              inst_2)
            (@AlgEquiv.aut F Ω (@Semifield.toCommSemiring F (@Field.toSemifield F inst))
              (@DivisionSemiring.toSemiring Ω (@Semifield.toDivisionSemiring Ω (@Field.toSemifield Ω inst_1))) inst_2))
          (@SetLike.instMembership
            (@Subgroup
              (@AlgEquiv F Ω Ω (@Semifield.toCommSemiring F (@Field.toSemifield F inst))
                (@DivisionSemiring.toSemiring Ω (@Semifield.toDivisionSemiring Ω (@Field.toSemifield Ω inst_1)))
                (@DivisionSemiring.toSemiring Ω (@Semifield.toDivisionSemiring Ω (@Field.toSemifield Ω inst_1))) inst_2
                inst_2)
              (@AlgEquiv.aut F Ω (@Semifield.toCommSemiring F (@Field.toSemifield F inst))
                (@DivisionSemiring.toSemiring Ω (@Semifield.toDivisionSemiring Ω (@Field.toSemifield Ω inst_1))) inst_2))
            (@AlgEquiv F Ω Ω (@Semifield.toCommSemiring F (@Field.toSemifield F inst))
              (@DivisionSemiring.toSemiring Ω (@Semifield.toDivisionSemiring Ω (@Field.toSemifield Ω inst_1)))
              (@DivisionSemiring.toSemiring Ω (@Semifield.toDivisionSemiring Ω (@Field.toSemifield Ω inst_1))) inst_2
              inst_2)
            (@Subgroup.instSetLike
              (@AlgEquiv F Ω Ω (@Semifield.toCommSemiring F (@Field.toSemifield F inst))

                (@DivisionSemiring.toSemiring Ω (@Semifield.toDivisionSemiring Ω (@Field.toSemifield Ω inst_1)))
                (@DivisionSemiring.toSemiring Ω (@Semifield.toDivisionSemiring Ω (@Field.toSemifield Ω inst_1))) inst_2
                inst_2)
              (@AlgEquiv.aut F Ω (@Semifield.toCommSemiring F (@Field.toSemifield F inst))
                (@DivisionSemiring.toSemiring Ω (@Semifield.toDivisionSemiring Ω (@Field.toSemifield Ω inst_1))) inst_2)))
          (@ValuationSubring.decompositionSubgroup F Ω inst inst_1 inst_2 A)
          (@OfNat.ofNat (@UpperTheory.Reformulated.B.RootEquality.G F Ω inst inst_1 inst_2) (nat_lit 1)
            (@One.toOfNat1 (@UpperTheory.Reformulated.B.RootEquality.G F Ω inst inst_1 inst_2)
              (@MulOne.toOne (@UpperTheory.Reformulated.B.RootEquality.G F Ω inst inst_1 inst_2)
                (@MulOneClass.toMulOne (@UpperTheory.Reformulated.B.RootEquality.G F Ω inst inst_1 inst_2)
                  (@Monoid.toMulOneClass (@UpperTheory.Reformulated.B.RootEquality.G F Ω inst inst_1 inst_2)
                    (@DivInvMonoid.toMonoid (@UpperTheory.Reformulated.B.RootEquality.G F Ω inst inst_1 inst_2)
                      (@Group.toDivInvMonoid (@UpperTheory.Reformulated.B.RootEquality.G F Ω inst inst_1 inst_2)
                        (@AlgEquiv.aut F Ω (@Semifield.toCommSemiring F (@Field.toSemifield F inst))
                          (@DivisionSemiring.toSemiring Ω (@Semifield.toDivisionSemiring Ω (@Field.toSemifield Ω inst_1)))
                          inst_2)))))))))
        (∀ (x : Ω),
          @LE.le (@ValuationSubring.ValueGroup Ω inst_1 A)
              (@Preorder.toLE (@ValuationSubring.ValueGroup Ω inst_1 A)
                (@PartialOrder.toPreorder (@ValuationSubring.ValueGroup Ω inst_1 A)
                  (@SemilatticeInf.toPartialOrder (@ValuationSubring.ValueGroup Ω inst_1 A)
                    (@Lattice.toSemilatticeInf (@ValuationSubring.ValueGroup Ω inst_1 A)
                      (@DistribLattice.toLattice (@ValuationSubring.ValueGroup Ω inst_1 A)
                        (@instDistribLatticeOfLinearOrder (@ValuationSubring.ValueGroup Ω inst_1 A)
                          (@LinearOrderedCommMonoidWithZero.toLinearOrder (@ValuationSubring.ValueGroup Ω inst_1 A)
                            (@LinearOrderedCommGroupWithZero.toLinearOrderedCommMonoidWithZero
                              (@ValuationSubring.ValueGroup Ω inst_1 A)
                              (@ValuationSubring.instLinearOrderedCommGroupWithZeroValueGroup Ω inst_1 A)))))))))
              (@DFunLike.coe
                (@Valuation Ω (@ValuationSubring.ValueGroup Ω inst_1 A)
                  (@LinearOrderedCommGroupWithZero.toLinearOrderedCommMonoidWithZero
                    (@ValuationSubring.ValueGroup Ω inst_1 A)
                    (@ValuationSubring.instLinearOrderedCommGroupWithZeroValueGroup Ω inst_1 A))
                  (@DivisionRing.toRing Ω (@Field.toDivisionRing Ω inst_1)))
                Ω (fun (x : Ω) ↦ @ValuationSubring.ValueGroup Ω inst_1 A)
                (@Valuation.instFunLike Ω (@ValuationSubring.ValueGroup Ω inst_1 A)
                  (@DivisionRing.toRing Ω (@Field.toDivisionRing Ω inst_1))
                  (@LinearOrderedCommGroupWithZero.toLinearOrderedCommMonoidWithZero
                    (@ValuationSubring.ValueGroup Ω inst_1 A)
                    (@ValuationSubring.instLinearOrderedCommGroupWithZeroValueGroup Ω inst_1 A)))
                (@ValuationSubring.valuation Ω inst_1 A) x)
              (@OfNat.ofNat (@ValuationSubring.ValueGroup Ω inst_1 A) (nat_lit 1)
                (@One.toOfNat1 (@ValuationSubring.ValueGroup Ω inst_1 A)
                  (@InvOneClass.toOne (@ValuationSubring.ValueGroup Ω inst_1 A)
                    (@DivInvOneMonoid.toInvOneClass (@ValuationSubring.ValueGroup Ω inst_1 A)
                      (@DivisionMonoid.toDivInvOneMonoid (@ValuationSubring.ValueGroup Ω inst_1 A)
                        (@DivisionCommMonoid.toDivisionMonoid (@ValuationSubring.ValueGroup Ω inst_1 A)
                          (@CommGroupWithZero.toDivisionCommMonoid (@ValuationSubring.ValueGroup Ω inst_1 A)
                            (@LinearOrderedCommGroupWithZero.toCommGroupWithZero (@ValuationSubring.ValueGroup Ω inst_1 A)
                              (@ValuationSubring.instLinearOrderedCommGroupWithZeroValueGroup Ω inst_1 A))))))))) →
            @LT.lt (@ValuationSubring.ValueGroup Ω inst_1 A)
              (@Preorder.toLT (@ValuationSubring.ValueGroup Ω inst_1 A)
                (@PartialOrder.toPreorder (@ValuationSubring.ValueGroup Ω inst_1 A)
                  (@SemilatticeInf.toPartialOrder (@ValuationSubring.ValueGroup Ω inst_1 A)
                    (@Lattice.toSemilatticeInf (@ValuationSubring.ValueGroup Ω inst_1 A)
                      (@DistribLattice.toLattice (@ValuationSubring.ValueGroup Ω inst_1 A)
                        (@instDistribLatticeOfLinearOrder (@ValuationSubring.ValueGroup Ω inst_1 A)
                          (@LinearOrderedCommMonoidWithZero.toLinearOrder (@ValuationSubring.ValueGroup Ω inst_1 A)
                            (@LinearOrderedCommGroupWithZero.toLinearOrderedCommMonoidWithZero
                              (@ValuationSubring.ValueGroup Ω inst_1 A)

                              (@ValuationSubring.instLinearOrderedCommGroupWithZeroValueGroup Ω inst_1 A)))))))))
              (@DFunLike.coe
                (@Valuation Ω (@ValuationSubring.ValueGroup Ω inst_1 A)
                  (@LinearOrderedCommGroupWithZero.toLinearOrderedCommMonoidWithZero
                    (@ValuationSubring.ValueGroup Ω inst_1 A)
                    (@ValuationSubring.instLinearOrderedCommGroupWithZeroValueGroup Ω inst_1 A))
                  (@DivisionRing.toRing Ω (@Field.toDivisionRing Ω inst_1)))
                Ω (fun (x : Ω) ↦ @ValuationSubring.ValueGroup Ω inst_1 A)
                (@Valuation.instFunLike Ω (@ValuationSubring.ValueGroup Ω inst_1 A)
                  (@DivisionRing.toRing Ω (@Field.toDivisionRing Ω inst_1))
                  (@LinearOrderedCommGroupWithZero.toLinearOrderedCommMonoidWithZero
                    (@ValuationSubring.ValueGroup Ω inst_1 A)
                    (@ValuationSubring.instLinearOrderedCommGroupWithZeroValueGroup Ω inst_1 A)))
                (@ValuationSubring.valuation Ω inst_1 A)
                (@HSub.hSub Ω Ω Ω
                  (@instHSub Ω
                    (@SubNegMonoid.toSub Ω
                      (@AddGroup.toSubNegMonoid Ω
                        (@AddGroupWithOne.toAddGroup Ω
                          (@Ring.toAddGroupWithOne Ω (@DivisionRing.toRing Ω (@Field.toDivisionRing Ω inst_1)))))))
                  (@DFunLike.coe (@UpperTheory.Reformulated.B.RootEquality.G F Ω inst inst_1 inst_2) Ω (fun (x : Ω) ↦ Ω)
                    (@AlgEquiv.instFunLike F Ω Ω (@Semifield.toCommSemiring F (@Field.toSemifield F inst))
                      (@DivisionSemiring.toSemiring Ω (@Semifield.toDivisionSemiring Ω (@Field.toSemifield Ω inst_1)))
                      (@DivisionSemiring.toSemiring Ω (@Semifield.toDivisionSemiring Ω (@Field.toSemifield Ω inst_1)))
                      inst_2 inst_2)
                    (@OfNat.ofNat (@UpperTheory.Reformulated.B.RootEquality.G F Ω inst inst_1 inst_2) (nat_lit 1)
                      (@One.toOfNat1 (@UpperTheory.Reformulated.B.RootEquality.G F Ω inst inst_1 inst_2)
                        (@MulOne.toOne (@UpperTheory.Reformulated.B.RootEquality.G F Ω inst inst_1 inst_2)
                          (@MulOneClass.toMulOne (@UpperTheory.Reformulated.B.RootEquality.G F Ω inst inst_1 inst_2)
                            (@Monoid.toMulOneClass (@UpperTheory.Reformulated.B.RootEquality.G F Ω inst inst_1 inst_2)
                              (@DivInvMonoid.toMonoid (@UpperTheory.Reformulated.B.RootEquality.G F Ω inst inst_1 inst_2)
                                (@Group.toDivInvMonoid (@UpperTheory.Reformulated.B.RootEquality.G F Ω inst inst_1 inst_2)
                                  (@AlgEquiv.aut F Ω (@Semifield.toCommSemiring F (@Field.toSemifield F inst))
                                    (@DivisionSemiring.toSemiring Ω
                                      (@Semifield.toDivisionSemiring Ω (@Field.toSemifield Ω inst_1)))
                                    inst_2))))))))
                    x)
                  x))
              (@OfNat.ofNat (@ValuationSubring.ValueGroup Ω inst_1 A) (nat_lit 1)
                (@One.toOfNat1 (@ValuationSubring.ValueGroup Ω inst_1 A)
                  (@InvOneClass.toOne (@ValuationSubring.ValueGroup Ω inst_1 A)
                    (@DivInvOneMonoid.toInvOneClass (@ValuationSubring.ValueGroup Ω inst_1 A)
                      (@DivisionMonoid.toDivInvOneMonoid (@ValuationSubring.ValueGroup Ω inst_1 A)
                        (@DivisionCommMonoid.toDivisionMonoid (@ValuationSubring.ValueGroup Ω inst_1 A)
                          (@CommGroupWithZero.toDivisionCommMonoid (@ValuationSubring.ValueGroup Ω inst_1 A)
                            (@LinearOrderedCommGroupWithZero.toCommGroupWithZero (@ValuationSubring.ValueGroup Ω inst_1 A)
                              (@ValuationSubring.instLinearOrderedCommGroupWithZeroValueGroup Ω inst_1 A)))))))))) := by
  exact fun A ↦ ⟨one_mem _, fun x _ ↦ by simp⟩

private theorem UpperTheory.Reformulated.B.RootEquality.p2mPrivateOriginal_algebra_smulCommClass_complex.{u_1, u_2} :
    ∀ {F : Type u_1} {Ω : Type u_2} [inst : Field F] [@NumberField F inst] [inst_2 : Field Ω]
      [inst_3 :
        @Algebra F Ω (@Semifield.toCommSemiring F (@Field.toSemifield F inst))
          (@DivisionSemiring.toSemiring Ω (@Semifield.toDivisionSemiring Ω (@Field.toSemifield Ω inst_2)))]
      (A : @ValuationSubring Ω inst_2) {σ : @UpperTheory.Reformulated.B.RootEquality.G F Ω inst inst_2 inst_3},
      @Membership.mem (@UpperTheory.Reformulated.B.RootEquality.G F Ω inst inst_2 inst_3) (Set (@UpperTheory.Reformulated.B.RootEquality.G F Ω inst inst_2 inst_3))
          (@Set.instMembership (@UpperTheory.Reformulated.B.RootEquality.G F Ω inst inst_2 inst_3))
          (@UpperTheory.Reformulated.B.RootEquality.Inertia F Ω inst inst_2 inst_3 A) σ →
        @Membership.mem (@UpperTheory.Reformulated.B.RootEquality.G F Ω inst inst_2 inst_3) (Set (@UpperTheory.Reformulated.B.RootEquality.G F Ω inst inst_2 inst_3))
          (@Set.instMembership (@UpperTheory.Reformulated.B.RootEquality.G F Ω inst inst_2 inst_3))

          (@UpperTheory.Reformulated.B.RootEquality.Inertia F Ω inst inst_2 inst_3 A)
          (@Inv.inv (@UpperTheory.Reformulated.B.RootEquality.G F Ω inst inst_2 inst_3)
            (@InvOneClass.toInv (@UpperTheory.Reformulated.B.RootEquality.G F Ω inst inst_2 inst_3)
              (@DivInvOneMonoid.toInvOneClass (@UpperTheory.Reformulated.B.RootEquality.G F Ω inst inst_2 inst_3)
                (@DivisionMonoid.toDivInvOneMonoid (@UpperTheory.Reformulated.B.RootEquality.G F Ω inst inst_2 inst_3)
                  (@Group.toDivisionMonoid (@UpperTheory.Reformulated.B.RootEquality.G F Ω inst inst_2 inst_3)
                    (@AlgEquiv.aut F Ω (@Semifield.toCommSemiring F (@Field.toSemifield F inst))
                      (@DivisionSemiring.toSemiring Ω (@Semifield.toDivisionSemiring Ω (@Field.toSemifield Ω inst_2)))
                      inst_3)))))
            σ) := by
  intro F Ω _ _ _ _ A σ hσ
  have hi := inv_mem hσ.1
  refine ⟨hi, fun x hx ↦ ?_⟩
  have h2 : A.valuation (σ⁻¹ x) ≤ 1 := by
    rw [ValuationSubring.valuation_le_one_iff] at hx ⊢
    have h := ValuationSubring.smul_mem_pointwise_smul σ⁻¹ x A hx
    open scoped Pointwise in rw [MulAction.mem_stabilizer_iff.1 hi] at h
    exact h
  have h3 := hσ.2 _ h2
  have : σ (σ⁻¹ x) = x := σ.apply_symm_apply x
  rw [this] at h3
  rwa [Valuation.map_sub_swap]

noncomputable def UpperTheory.Reformulated.B.RootEquality.Ine.{u_1, u_2} :
    {F : Type u_1} →
      {Ω : Type u_2} →
        [inst : Field F] →
          [@NumberField F inst] →
            [inst_2 : Field Ω] →
              [inst_3 :
                  @Algebra F Ω (@Semifield.toCommSemiring F (@Field.toSemifield F inst))
                    (@DivisionSemiring.toSemiring Ω (@Semifield.toDivisionSemiring Ω (@Field.toSemifield Ω inst_2)))] →
                @ValuationSubring Ω inst_2 →
                  @Subgroup (@UpperTheory.Reformulated.B.RootEquality.G F Ω inst inst_2 inst_3)
                    (@AlgEquiv.aut F Ω (@Semifield.toCommSemiring F (@Field.toSemifield F inst))
                      (@DivisionSemiring.toSemiring Ω (@Semifield.toDivisionSemiring Ω (@Field.toSemifield Ω inst_2)))
                      inst_3) :=
    fun {F : Type u_1} {Ω : Type u_2} [inst : Field F] [inst_1 : @NumberField F inst] [inst_2 : Field Ω]
        [inst_3 :
          @Algebra F Ω (@Semifield.toCommSemiring F (@Field.toSemifield F inst))
            (@DivisionSemiring.toSemiring Ω (@Semifield.toDivisionSemiring Ω (@Field.toSemifield Ω inst_2)))]
        (A : @ValuationSubring Ω inst_2) ↦
      @Subgroup.mk (@UpperTheory.Reformulated.B.RootEquality.G F Ω inst inst_2 inst_3)
        (@AlgEquiv.aut F Ω (@Semifield.toCommSemiring F (@Field.toSemifield F inst))
          (@DivisionSemiring.toSemiring Ω (@Semifield.toDivisionSemiring Ω (@Field.toSemifield Ω inst_2))) inst_3)
        (@Submonoid.mk (@UpperTheory.Reformulated.B.RootEquality.G F Ω inst inst_2 inst_3)
          (@Monoid.toMulOneClass (@UpperTheory.Reformulated.B.RootEquality.G F Ω inst inst_2 inst_3)
            (@DivInvMonoid.toMonoid (@UpperTheory.Reformulated.B.RootEquality.G F Ω inst inst_2 inst_3)
              (@Group.toDivInvMonoid (@UpperTheory.Reformulated.B.RootEquality.G F Ω inst inst_2 inst_3)
                (@AlgEquiv.aut F Ω (@Semifield.toCommSemiring F (@Field.toSemifield F inst))
                  (@DivisionSemiring.toSemiring Ω (@Semifield.toDivisionSemiring Ω (@Field.toSemifield Ω inst_2)))
                  inst_3))))
          (@Subsemigroup.mk (@UpperTheory.Reformulated.B.RootEquality.G F Ω inst inst_2 inst_3)
            (@MulOne.toMul (@UpperTheory.Reformulated.B.RootEquality.G F Ω inst inst_2 inst_3)
              (@MulOneClass.toMulOne (@UpperTheory.Reformulated.B.RootEquality.G F Ω inst inst_2 inst_3)
                (@Monoid.toMulOneClass (@UpperTheory.Reformulated.B.RootEquality.G F Ω inst inst_2 inst_3)
                  (@DivInvMonoid.toMonoid (@UpperTheory.Reformulated.B.RootEquality.G F Ω inst inst_2 inst_3)
                    (@Group.toDivInvMonoid (@UpperTheory.Reformulated.B.RootEquality.G F Ω inst inst_2 inst_3)
                      (@AlgEquiv.aut F Ω (@Semifield.toCommSemiring F (@Field.toSemifield F inst))
                        (@DivisionSemiring.toSemiring Ω (@Semifield.toDivisionSemiring Ω (@Field.toSemifield Ω inst_2)))
                        inst_3))))))
            (@UpperTheory.Reformulated.B.RootEquality.Inertia F Ω inst inst_2 inst_3 A) (@UpperTheory.Reformulated.B.RootEquality.p2mPrivateOriginal_aux11 F Ω inst inst_1 inst_2 inst_3 A))
          (@UpperTheory.Reformulated.B.RootEquality.p2mPrivateOriginal_aux12 F Ω inst inst_2 inst_3 A))
        (@UpperTheory.Reformulated.B.RootEquality.p2mPrivateOriginal_algebra_smulCommClass_complex F Ω inst inst_1 inst_2 inst_3 A)
namespace UpperTheory.Reformulated.B.RootEquality
section Grp
variable {R D M : Type} [CommRing R] [Group D] [TopologicalSpace D] [IsTopologicalGroup D]
  [AddCommGroup M] [Module R M] (ρ : Representation R D M)
def ZK (K : Subgroup D) : Submodule R (D → M) where
  carrier := {z | z ∈ Zl ρ ∧ ∀ g ∈ K, z g = 0}
  add_mem' hx hy := ⟨add_mem hx.1 hy.1, fun g hg ↦ by simp [hx.2 g hg, hy.2 g hg]⟩
  zero_mem' := ⟨zero_mem _, fun _ _ ↦ rfl⟩
  smul_mem' c x hx := ⟨Submodule.smul_mem _ c hx.1, fun g hg ↦ by simp [hx.2 g hg]⟩
def Fix (K : Subgroup D) : Submodule R M where
  carrier := {m | ∀ g ∈ K, ρ g m = m}
  add_mem' hx hy := fun g hg ↦ by simp [hx g hg, hy g hg]
  zero_mem' := fun _ _ ↦ by simp
  smul_mem' c x hx := fun g hg ↦ by simp [hx g hg]
def cob : M →ₗ[R] (D → M) where
  toFun b := fun g ↦ ρ g b - b
  map_add' a b := by ext g; simp only [map_add, Pi.add_apply]; abel
  map_smul' c b := by ext g; simp [smul_sub]
end Grp
end UpperTheory.Reformulated.B.RootEquality
namespace UpperTheory.Reformulated.B.RootEquality
open NumberField IsDedekindDomain
section NT
variable {F Ω : Type} [Field F] [Field Ω] [Algebra F Ω] (A : ValuationSubring Ω)
theorem int_mem (b : 𝓞 Ω) : (b : Ω) ∈ A := by
  have h : IsIntegral A (b : Ω) := b.isIntegral_coe.tower_top
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.1 h
  exact hy ▸ y.2
noncomputable def cen : Ideal (𝓞 Ω) :=
  Ideal.comap ((algebraMap (𝓞 Ω) Ω).codRestrict A (int_mem A)) (IsLocalRing.maximalIdeal A)
instance : (cen A).IsPrime := Ideal.comap_isPrime _ _
end NT
end UpperTheory.Reformulated.B.RootEquality
namespace UpperTheory.Reformulated.B.RootEquality
open NumberField IsDedekindDomain
section Fr
variable {F Ω : Type} [Field F] [NumberField F] [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω]
  {A : ValuationSubring Ω} {v : HeightOneSpectrum (𝓞 F)}
end Fr
end UpperTheory.Reformulated.B.RootEquality


