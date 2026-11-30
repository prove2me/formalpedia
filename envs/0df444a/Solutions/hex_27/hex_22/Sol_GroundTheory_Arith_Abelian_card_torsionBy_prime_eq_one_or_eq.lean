-- Prove2me | solution 1 for GroundTheory.Arith.Abelian.card_torsionBy_prime_eq_one_or_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T11:13:10.715448+00:00
-- url     : https://prove2.me/submissions/16d4d676-5505-485c-b9bc-0ec7efc44071

import Mathlib
import Definitions.hex_82.hex_0b.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_DualIsogenyExists
import Definitions.hex_e3.hex_af.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_Supersingular
import Theorems.hex_bb.hex_4a.Thm_GroundTheory_Arith_Abelian_finite_torsionBy_natCast
import Theorems.hex_91.hex_fa.Thm_GroundTheory_Arith_Abelian_card_torsionBy_prime_lt

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Arith GroundTheory.Arith.Abelian
open WeierstrassCurve WeierstrassCurve.Affine
universe u
variable {F : Type u} [Field F] [IsAlgClosed F] [DecidableEq F] (E : WeierstrassCurve F)
  [E.IsElliptic] (p : ℕ) [hp : Fact p.Prime] [CharP F p]
namespace GroundTheory.Arith.Abelian
theorem _root_.solution :
    Nat.card (AddSubgroup.torsionBy E.toAffine.Point (p : ℤ)) = 1 ∨
      Nat.card (AddSubgroup.torsionBy E.toAffine.Point (p : ℤ)) = p := by
  have := finite_torsionBy_natCast E hp.out.ne_zero
  let _ : Module (ZMod p) (AddSubgroup.torsionBy E.toAffine.Point (p : ℕ)) :=
    AddSubgroup.torsionBy.zmodModule
  have _ : Fintype (AddSubgroup.torsionBy E.toAffine.Point (p : ℕ)) := Fintype.ofFinite _
  have hc : Fintype.card (AddSubgroup.torsionBy E.toAffine.Point (p : ℕ)) =
      p ^ Module.finrank (ZMod p) (AddSubgroup.torsionBy E.toAffine.Point (p : ℕ)) := by
    rw [Module.card_eq_pow_finrank (K := ZMod p), ZMod.card]
  have hlt := card_torsionBy_prime_lt E p
  rw [Nat.card_eq_fintype_card, hc] at hlt ⊢
  have hd : Module.finrank (ZMod p) (AddSubgroup.torsionBy E.toAffine.Point (p : ℕ)) < 2 :=
    (Nat.pow_lt_pow_iff_right hp.out.one_lt).mp hlt
  interval_cases Module.finrank (ZMod p) (AddSubgroup.torsionBy E.toAffine.Point (p : ℕ))
  · left; rfl
  · right; rw [pow_one]
end GroundTheory.Arith.Abelian
