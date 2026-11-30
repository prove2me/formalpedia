-- Prove2me | solution 1 for PeterfalviProblem.mem_commSubgroup_of_square
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T07:37:41.693946+00:00
-- url     : https://prove2.me/submissions/e8cdbc81-3c25-4789-a34a-e1c7d1bbae12

import Definitions.hex_1f.hex_95.Def_PeterfalviProblem_Algebra_InverseClosedSubgroup
import Definitions.hex_11.hex_00.Def_PeterfalviProblem_Proof_FieldLayers
import Definitions.hex_a8.hex_fa.Def_PeterfalviProblem_Proof_CommutingSubgroup
import Theorems.hex_a9.hex_37.Thm_PeterfalviProblem_Paley_isSquare_or_isSquare_neg
import Theorems.hex_c1.hex_57.Thm_PeterfalviProblem_conjGen_def
import Theorems.hex_18.hex_d6.Thm_PeterfalviProblem_layerFieldHom_apply
import Theorems.hex_04.hex_a8.Thm_PeterfalviProblem_normOneMulAction_apply
import Theorems.hex_9b.hex_38.Thm_PeterfalviProblem_normOneVal_inv
import Theorems.hex_a7.hex_0f.Thm_PeterfalviProblem_normOneVal_mul
import Theorems.hex_3e.hex_a6.Thm_PeterfalviProblem_normOneVal_pow
attribute [local simp] PeterfalviProblem.conjGen_def
attribute [local simp] PeterfalviProblem.layerFieldHom_apply
attribute [local simp] PeterfalviProblem.normOneMulAction_apply
attribute [local simp] PeterfalviProblem.normOneVal_inv
attribute [local simp] PeterfalviProblem.normOneVal_mul
attribute [local simp] PeterfalviProblem.normOneVal_pow



set_option autoImplicit false
open PeterfalviProblem
variable {p q : ℕ} [Fact p.Prime] {G : Type*} [Group G]
namespace PeterfalviProblem
theorem _root_.solution (data : Witness p q G) (hp : p = 3) (hq : q ≠ 0)
    (hqodd : Odd q) {e : ℕ} (he : Odd e) {c s : GaloisField p q} (hc0 : c ≠ 0)
    (hkey : ∀ v : GaloisField p q, IsSquare v → v ≠ 0 →
      Commute (layerFieldHom data 0 (Multiplicative.ofAdd (c * v)))
        (layerFieldHom data 1 (Multiplicative.ofAdd (s * (c * v) ^ e)))) :
    s ∈ commSubgroup data e := by
  classical
  subst hp
  let : Fintype (GaloisField 3 q) := Fintype.ofFinite _
  have : CharP (GaloisField 3 q) 3 := by
    rw [← Algebra.charP_iff (ZMod 3) (GaloisField 3 q) 3]
    exact ZMod.charP 3
  have hcard : Fintype.card (GaloisField 3 q) = 3 ^ q := by
    rw [← Nat.card_eq_fintype_card]
    exact GaloisField.card 3 q hq
  have hchar2 : ringChar (GaloisField 3 q) ≠ 2 := by
    rw [ringChar.eq (GaloisField 3 q) 3]
    norm_num
  have h4 : Fintype.card (GaloisField 3 q) % 4 = 3 := by
    rw [hcard]
    have hq2 : q % 2 = 1 := Nat.odd_iff.mp hqodd
    have hk : q = 2 * (q / 2) + 1 := by omega
    rw [hk, pow_succ, pow_mul, Nat.mul_mod, Nat.pow_mod]
    norm_num
  have he0 : e ≠ 0 := by
    have := Nat.odd_iff.mp he
    omega
  intro t
  rcases eq_or_ne t 0 with rfl | ht0
  · simp [zero_pow he0]
  have hz0 : t * c⁻¹ ≠ 0 := mul_ne_zero ht0 (inv_ne_zero hc0)
  rcases Paley.isSquare_or_isSquare_neg hchar2 h4 hz0 with hsq | hnsq
  · have hv : c * (t * c⁻¹) = t := by
      rw [mul_comm t, ← mul_assoc, mul_inv_cancel₀ hc0, one_mul]
    have hcm := hkey (t * c⁻¹) hsq hz0
    rwa [hv] at hcm
  · have hv : c * -(t * c⁻¹) = -t := by
      rw [mul_neg, mul_comm t, ← mul_assoc, mul_inv_cancel₀ hc0, one_mul]
    have hcm := hkey (-(t * c⁻¹)) hnsq (neg_ne_zero.mpr hz0)
    rw [hv] at hcm
    have hb : s * (-t) ^ e = -(s * t ^ e) := by
      rw [he.neg_pow]
      ring
    rw [hb, ofAdd_neg, map_inv, ofAdd_neg, map_inv] at hcm
    simpa using hcm.inv_inv
end PeterfalviProblem
