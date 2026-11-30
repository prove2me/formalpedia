-- Prove2me | solution 1 for GroundTheory.Arith.Abelian.IsOrdinary.insepDeg_mulIsogeny
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T17:35:45.075365+00:00
-- url     : https://prove2.me/submissions/7647daeb-fd84-40cc-b731-863f0067900b

import Mathlib
import Definitions.hex_82.hex_0b.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_DualIsogenyExists
import Definitions.hex_e3.hex_af.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_Supersingular
import Theorems.hex_85.hex_36.Thm_GroundTheory_Arith_Abelian_IsOrdinary_card_torsionBy_prime
import Theorems.hex_bc.hex_d0.Thm_GroundTheory_Arith_Abelian_card_ker_mulIsogeny_natCast
import Theorems.hex_aa.hex_cc.Thm_GroundTheory_Arith_Abelian_Isogeny_degree_eq_insepDeg_mul
import Theorems.hex_ba.hex_11.Thm_GroundTheory_Arith_Abelian_degree_mulIsogeny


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
namespace IsOrdinary
theorem _root_.solution (h : IsOrdinary E p) (hn : (p : ℤ) ≠ 0) :
    (mulIsogeny E p hn).insepDeg = p := by
  have hd := (mulIsogeny E p hn).degree_eq_insepDeg_mul
  rw [degree_mulIsogeny, Int.natAbs_natCast, card_ker_mulIsogeny_natCast,
    h.card_torsionBy_prime, sq] at hd
  exact (Nat.eq_of_mul_eq_mul_right hp.out.pos hd).symm
end IsOrdinary
end GroundTheory.Arith.Abelian
