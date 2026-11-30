-- Prove2me | solution 1 for UpperTheory.Reformulated.B.GenericMap.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T02:36:51.978091+00:00
-- url     : https://prove2.me/submissions/17b558ea-23ed-4368-aa20-d3ec46e7f3e5

import Mathlib
import Definitions.hex_50.hex_e0.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_GenericMap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
namespace UpperTheory.Reformulated.B.GenericMap.Hlp
private theorem units_nat {Ω : Type} [Field Ω] (S : Subring Ω)
    (hp : ∀ r : ℕ, r.Prime → ((r : Ω) ≠ 0 ∧ (r : Ω) ∈ S ∧ (r : Ω)⁻¹ ∈ S)) :
    ∀ n : ℕ, n ≠ 0 → ((n : Ω) ≠ 0 ∧ (n : Ω) ∈ S ∧ (n : Ω)⁻¹ ∈ S) := by
  intro n
  induction n using Nat.recOnMul with
  | zero => intro h; exact absurd rfl h
  | one => intro _; simp [S.one_mem]
  | prime p hpp => intro _; exact hp p hpp
  | mul a b ha hb =>
    intro hab
    have ha0 : a ≠ 0 := fun h => hab (by simp [h])
    have hb0 : b ≠ 0 := fun h => hab (by simp [h])
    obtain ⟨a1, a2, a3⟩ := ha ha0
    obtain ⟨b1, b2, b3⟩ := hb hb0
    refine ⟨by push_cast; exact mul_ne_zero a1 b1, by push_cast; exact S.mul_mem a2 b2, ?_⟩
    push_cast; rw [mul_inv]; exact S.mul_mem a3 b3
end UpperTheory.Reformulated.B.GenericMap.Hlp
end

set_option autoImplicit false

namespace UpperTheory.Reformulated.B.GenericMap
theorem _root_.solution :
    ∀ {X : AlgebraicGeometry.Scheme} {Ω : Type} [inst : Field Ω]
      {ξ :
        @Quiver.Hom AlgebraicGeometry.Scheme
          (@CategoryTheory.ReflQuiver.toQuiver AlgebraicGeometry.Scheme
            (@CategoryTheory.catToReflQuiver AlgebraicGeometry.Scheme AlgebraicGeometry.Scheme.instCategory))
          (AlgebraicGeometry.Spec (@CommRingCat.of Ω (@Field.toCommRing Ω inst))) X}
      {q : @UpperTheory.Reformulated.B.GenericMap.Cpt X Ω inst ξ},
      @UpperTheory.Reformulated.B.GenericMap.Char0 X Ω inst ξ q →
        ∀ (n : Nat),
          @Ne Nat n (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) →
            @UpperTheory.Reformulated.B.GenericMap.unitAt X Ω inst ξ q
              (@Nat.cast Ω
                (@AddMonoidWithOne.toNatCast Ω
                  (@AddGroupWithOne.toAddMonoidWithOne Ω
                    (@Ring.toAddGroupWithOne Ω (@DivisionRing.toRing Ω (@Field.toDivisionRing Ω inst)))))
                n) := by
  intro X Ω inst ξ q hq n hn
  have key := UpperTheory.Reformulated.B.GenericMap.Hlp.units_nat (UpperTheory.Reformulated.B.GenericMap.regAt ξ q)
    (fun r hr => by
      have := hq r hr
      unfold UpperTheory.Reformulated.B.GenericMap.InFibre at this
      exact not_not.mp this) n hn
  exact key
end UpperTheory.Reformulated.B.GenericMap
