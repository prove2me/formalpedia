-- Prove2me | solution 1 for LateralTheory.E.L_prim_locPf.ee_nil
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T20:12:08.804918+00:00
-- url     : https://prove2.me/submissions/98ef8cfa-89e0-4e36-bcd2-b275f228a9d9

import Definitions.hex_25.hex_76.Def_Development_EtaleCohomology_EtaleSheaves_LeafKumSpecPfEv
import Definitions.hex_25.hex_80.Def_Development_EtaleCohomology_EtaleSheaves_LPrimLocPf
import Theorems.hex_a9.hex_2b.Thm_LateralTheory_E_L_prim_locPf_prim_pow_q
import Theorems.hex_f1.hex_f2.Thm_LateralTheory_E_L_prim_locPf_prim_isPrim
import Theorems.hex_23.hex_e6.Thm_LateralTheory_E_L_prim_locPf_ee_kill

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.L_prim_locPf
namespace LateralTheory.E.L_prim_locPf
theorem _root_.solution {q : ℕ} [NeZero q] {A : Type} [CommRing A] (ζ ξ : Prim q A) (a : ℕ) (ha : ¬ a.Coprime q) :
    IsNilpotent (ee ζ ξ.1 a) := by
  rw [← mem_nilradical, nilradical_eq_sInf, Submodule.mem_sInf]
  intro p hp
  haveI : Ideal.IsPrime p := hp
  rw [← Ideal.Quotient.eq_zero_iff_mem]
  by_contra hne
  have hk := congrArg (Ideal.Quotient.mk p) (ee_kill ζ ξ.1 (prim_pow_q ξ) a)
  rw [map_mul, map_zero, map_sub, map_pow] at hk
  have he : Ideal.Quotient.mk p ξ.1 = (Ideal.Quotient.mk p ζ.1) ^ a :=
    sub_eq_zero.1 ((mul_eq_zero.1 hk).resolve_left hne)
  have hξ := prim_isPrim (Ideal.Quotient.mk p) ξ
  have hζ := prim_isPrim (Ideal.Quotient.mk p) ζ
  rw [he] at hξ
  exact ha ((hζ.pow_iff_coprime (Nat.pos_of_ne_zero (NeZero.ne q)) a).1 hξ)
end LateralTheory.E.L_prim_locPf
