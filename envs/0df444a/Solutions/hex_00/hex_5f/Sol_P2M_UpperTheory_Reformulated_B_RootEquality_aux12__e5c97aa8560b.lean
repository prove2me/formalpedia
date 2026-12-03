-- Prove2me | solution 1 for P2M_UpperTheory_Reformulated_B_RootEquality_aux12__e5c97aa8560b
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-02T21:33:07.150152+00:00
-- url     : https://prove2.me/submissions/b299f012-3b11-4963-817f-50c2b99de7d7

import Mathlib
import Definitions.hex_37.hex_b5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_ResMapBijective
import Definitions.hex_9d.hex_20.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_CoboundaryCriterion
import Definitions.hex_4a.hex_f9.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_RootEquality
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

namespace UpperTheory.Reformulated.B.RootEquality.aux12
theorem _root_.solution.{u_1, u_2} :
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
end UpperTheory.Reformulated.B.RootEquality.aux12
