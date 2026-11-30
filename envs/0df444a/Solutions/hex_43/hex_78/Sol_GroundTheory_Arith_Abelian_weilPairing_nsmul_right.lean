-- Prove2me | solution 1 for GroundTheory.Arith.Abelian.weilPairing_nsmul_right
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T10:18:56.583677+00:00
-- url     : https://prove2.me/submissions/edd52f14-d23e-431f-a13f-0e0c54eca791

import Mathlib
import Definitions.hex_e5.hex_c1.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_WeilPairing
import Definitions.hex_41.hex_ba.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_WeilGaloisFunctionField
import Definitions.hex_b7.hex_9a.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_TateDeterminant
import Definitions.hex_a6.hex_7b.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_WeilPairingTate

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Arith GroundTheory.Arith.Abelian
open WeierstrassCurve
universe u
variable {F : Type u} [Field F] [DecidableEq F] [IsAlgClosed F] {W : WeierstrassCurve F}
  [W.IsElliptic]
namespace GroundTheory.Arith.Abelian
theorem _root_.solution {n : ℕ} (hn : (n : F) ≠ 0) {S T : W.toAffine.Point}
    (hS : n • S = 0) (hT : n • T = 0) (m : ℕ) :
    weilPairing W n S (m • T) = weilPairing W n S T ^ m := by
  induction m with
  | zero =>
    rw [zero_smul, pow_zero]
    have h := weilPairing_add_right hn hS (smul_zero n) (smul_zero n)
    rw [add_zero] at h
    exact mul_left_cancel₀ (weilPairing_ne_zero hn hS (smul_zero n)) (h.symm.trans (mul_one _).symm)
  | succ m ih =>
    have hmT : n • (m • T) = 0 := by rw [smul_comm, hT, smul_zero]
    rw [succ_nsmul, weilPairing_add_right hn hS hmT hT, ih, pow_succ]
end GroundTheory.Arith.Abelian
