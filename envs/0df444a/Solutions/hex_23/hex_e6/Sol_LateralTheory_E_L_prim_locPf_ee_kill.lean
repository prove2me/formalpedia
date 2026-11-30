-- Prove2me | solution 1 for LateralTheory.E.L_prim_locPf.ee_kill
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T20:09:29.58687+00:00
-- url     : https://prove2.me/submissions/cc5162d0-6941-4f24-9008-67052b6db5a1

import Definitions.hex_25.hex_76.Def_Development_EtaleCohomology_EtaleSheaves_LeafKumSpecPfEv
import Definitions.hex_25.hex_80.Def_Development_EtaleCohomology_EtaleSheaves_LPrimLocPf
import Theorems.hex_a9.hex_2b.Thm_LateralTheory_E_L_prim_locPf_prim_pow_q
import Theorems.hex_4e.hex_d7.Thm_LateralTheory_E_L_prim_locPf_zeta_mul_yy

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
variable {q : ℕ} [NeZero q] {A : Type} [CommRing A] (ζ : Prim q A) (x : A)
namespace LateralTheory.E.L_prim_locPf
theorem _root_.solution (hx : x ^ q = 1) (a : ℕ) : ee ζ x a * (x - ζ.1 ^ a) = 0 := by
  have h1 : x - ζ.1 ^ a = ζ.1 ^ a * (yy ζ x a - 1) := by
    rw [mul_sub, zeta_mul_yy, mul_one]
  have hy : (yy ζ x a) ^ q = 1 := by
    unfold yy
    rw [mul_pow, hx, ← pow_mul, mul_comm (a * (q - 1)) q, pow_mul, prim_pow_q, one_pow, one_mul]
  unfold ee
  rw [h1]
  calc _ = ((ζ.2.1.unit⁻¹ : Aˣ) : A) * ζ.1 ^ a * ((∑ j ∈ Finset.range q, (yy ζ x a) ^ j) * (yy ζ x a - 1)) := by ring
    _ = 0 := by rw [geom_sum_mul, hy, sub_self, mul_zero]
end LateralTheory.E.L_prim_locPf
