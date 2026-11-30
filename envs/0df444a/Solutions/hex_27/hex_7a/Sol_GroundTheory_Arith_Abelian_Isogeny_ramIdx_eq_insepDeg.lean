-- Prove2me | solution 1 for GroundTheory.Arith.Abelian.Isogeny.ramIdx_eq_insepDeg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T11:54:11.235818+00:00
-- url     : https://prove2.me/submissions/70452e44-018a-4f0c-9d92-c66b0fea37fd

import Mathlib
import Definitions.hex_07.hex_38.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_IsogenyValuation
import Definitions.hex_82.hex_0b.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_DualIsogenyExists
import Definitions.hex_e5.hex_c1.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_WeilPairing
import Definitions.hex_af.hex_aa.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_IsogenyRamification
import Theorems.hex_1c.hex_8a.Thm_GroundTheory_Arith_Abelian_ramIdx_mulIsogeny_mul_card_ker
import Theorems.hex_28.hex_c6.Thm_GroundTheory_Arith_Abelian_Isogeny_ramIdx_dvd_insepDeg
import Theorems.hex_4e.hex_a5.Thm_GroundTheory_Arith_Abelian_Isogeny_card_ker_comp
import Theorems.hex_1e.hex_16.Thm_GroundTheory_Arith_Abelian_Isogeny_degree_dual
import Theorems.hex_aa.hex_cc.Thm_GroundTheory_Arith_Abelian_Isogeny_degree_eq_insepDeg_mul
import Theorems.hex_b6.hex_64.Thm_GroundTheory_Arith_Abelian_Isogeny_dual_comp
import Theorems.hex_b9.hex_5b.Thm_GroundTheory_Arith_Abelian_Isogeny_insepDeg_pos
import Theorems.hex_5f.hex_c0.Thm_GroundTheory_Arith_Abelian_Isogeny_ramIdx_comp
import Theorems.hex_e9.hex_aa.Thm_GroundTheory_Arith_Abelian_Isogeny_ramIdx_pos


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Arith GroundTheory.Arith.Abelian
open Polynomial WeierstrassCurve WeierstrassCurve.Affine WeierstrassCurve.Affine.CoordinateRing
  IsDedekindDomain WithZero IntermediateField
universe u
variable {F : Type u} [Field F] [IsAlgClosed F] [DecidableEq F] {E E' E'' : WeierstrassCurve F}
  [E.IsElliptic] [E'.IsElliptic] [E''.IsElliptic]
open GroundTheory.Arith.Abelian.Isogeny
namespace GroundTheory.Arith.Abelian.Isogeny
theorem _root_.solution (φ : Isogeny E E') : φ.ramIdx = φ.insepDeg := by
  set d := φ.degree
  have hd : (d : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr φ.degree_pos.ne'
  have hc := φ.dual_comp
  have he : φ.dual.ramIdx * φ.ramIdx = (mulIsogeny E d hd).ramIdx := by
    rw [← ramIdx_comp, hc]
  have hk : Nat.card φ.dual.pointHom.ker * Nat.card φ.pointHom.ker =
      Nat.card (mulIsogeny E d hd).pointHom.ker := by
    rw [← card_ker_comp, hc]
  have h1 := ramIdx_mulIsogeny_mul_card_ker E (d : ℤ) hd
  rw [Int.natAbs_natCast, ← he, ← hk] at h1
  have hq1 := φ.degree_eq_insepDeg_mul
  have hq2 := φ.dual.degree_eq_insepDeg_mul
  rw [degree_dual] at hq2
  have hk1 : 0 < Nat.card φ.pointHom.ker := Nat.card_pos
  have hk2 : 0 < Nat.card φ.dual.pointHom.ker := Nat.card_pos
  have heq : φ.dual.ramIdx * φ.ramIdx = φ.dual.insepDeg * φ.insepDeg := by
    have : (φ.dual.ramIdx * φ.ramIdx) * (Nat.card φ.dual.pointHom.ker * Nat.card φ.pointHom.ker) =
        (φ.dual.insepDeg * φ.insepDeg) *
          (Nat.card φ.dual.pointHom.ker * Nat.card φ.pointHom.ker) := by
      calc _ = d ^ 2 := by rw [← h1]
        _ = _ := by
          rw [sq]
          show φ.degree * φ.degree = _
          nth_rewrite 1 [hq2]
          rw [hq1]
          ring
    exact Nat.eq_of_mul_eq_mul_right (Nat.mul_pos hk2 hk1) this
  have l1 := Nat.le_of_dvd φ.insepDeg_pos φ.ramIdx_dvd_insepDeg
  have l2 := Nat.le_of_dvd φ.dual.insepDeg_pos φ.dual.ramIdx_dvd_insepDeg
  have p1 := φ.ramIdx_pos
  have p2 := φ.dual.ramIdx_pos
  by_contra hne
  have hlt : φ.ramIdx < φ.insepDeg := lt_of_le_of_ne l1 hne
  have : φ.dual.ramIdx * φ.ramIdx < φ.dual.insepDeg * φ.insepDeg :=
    calc φ.dual.ramIdx * φ.ramIdx < φ.dual.ramIdx * φ.insepDeg := Nat.mul_lt_mul_of_pos_left hlt p2
      _ ≤ φ.dual.insepDeg * φ.insepDeg := Nat.mul_le_mul_right _ l2
  omega
end GroundTheory.Arith.Abelian.Isogeny
