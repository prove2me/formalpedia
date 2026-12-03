-- Prove2me | solution 1 for P2M_UpperTheory_Reformulated_B_RootEquality_algebra_smulCommClass_complex__6282822b6a52
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-02T21:33:03.493529+00:00
-- url     : https://prove2.me/submissions/32bf74e5-23c4-43c4-bc1f-984072619a65

import Mathlib
import Definitions.hex_37.hex_b5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_ResMapBijective
import Definitions.hex_9d.hex_20.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_CoboundaryCriterion
import Definitions.hex_4a.hex_f9.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_RootEquality

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

namespace UpperTheory.Reformulated.B.RootEquality.algebra_smulCommClass_complex
theorem _root_.solution.{u_1, u_2} :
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
end UpperTheory.Reformulated.B.RootEquality.algebra_smulCommClass_complex
