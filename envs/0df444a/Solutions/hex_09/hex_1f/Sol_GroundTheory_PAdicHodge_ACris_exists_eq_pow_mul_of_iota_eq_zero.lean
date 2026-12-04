-- Prove2me | solution 1 for GroundTheory.PAdicHodge.ACris.exists_eq_pow_mul_of_iota_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T06:49:53.404243+00:00
-- url     : https://prove2.me/submissions/25dcca00-7330-4ec5-87c7-ef53d268a5a5

import Mathlib
import Definitions.hex_8c.hex_21.Def_GroundTheory_PAdicHodge_ACrisBdR
import Definitions.hex_cc.hex_01.Def_GroundTheory_PAdicHodge_ACrisBdRInj
import Theorems.hex_52.hex_2a.Thm_GroundTheory_PAdicHodge_ACris_mem_acrisZero_of_forall_dvd
import Theorems.hex_5e.hex_0d.Thm_GroundTheory_PAdicHodge_ACris_iotaM_eq_zero
import Theorems.hex_eb.hex_3d.Thm_GroundTheory_PAdicHodge_ACris_coe_iotaZero
import Theorems.hex_0f.hex_fa.Thm_GroundTheory_PAdicHodge_AdicCompletion_extendRingHom_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.PAdicHodge
open _root_.WittVector
open GroundTheory.PAdicHodge.ACris
variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]
variable {p : ℕ} [hp : Fact p.Prime] [IsPerfectoidField K p] [CharZero K]
local notation "θ" => fontaineTheta (normInteger K) p
local notation "𝔸" => Localization.Away (p : AInf K p)
set_option maxHeartbeats 1600000
namespace GroundTheory.PAdicHodge.ACris
private theorem _root_.p2mImportedProof {y : ACris K p} (hy : iota K p y = 0) {k : ℕ}
    {yk : ACrisZero K p}
    (ha : y - _root_.AdicCompletion.of _ _ yk ∈
      (Ideal.span {(p : ACrisZero K p)} ^ k).map (algebraMap (ACrisZero K p) (ACris K p))) :
    ∃ z ∈ ACrisZero K p, (yk : 𝔸) = (p : 𝔸) ^ k * z := by
  have hu := isUnit_natCast (K := K) (p := p) hp.out.ne_zero
  refine ⟨↑(hu.unit⁻¹ ^ k) * (yk : 𝔸), ?_, ?_⟩
  · refine mem_acrisZero_of_forall_dvd fun m => ?_

    have h1 : embedding₂ K p m (y - _root_.AdicCompletion.of _ _ yk) ∈ Ideal.span {(p : acrisQ K p m)} ^ k := by
      have hle : (Ideal.span {(p : ACrisZero K p)} ^ k).map
          ((embedding₂ K p m).comp (algebraMap (ACrisZero K p) (ACris K p))) ≤
          Ideal.span {(p : acrisQ K p m)} ^ k := by
        rw [Ideal.map_le_iff_le_comap]
        refine (Ideal.pow_right_mono ?_ k).trans (Ideal.le_comap_pow _ k)
        rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, Ideal.mem_comap, map_natCast]
        exact Ideal.mem_span_singleton_self _
      apply hle
      rw [← Ideal.map_map]
      exact Ideal.mem_map_of_mem _ ha
    rw [map_sub, iotaM_eq_zero hy, zero_sub, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at h1
    obtain ⟨t, ht⟩ := h1
    obtain ⟨s, hs, hst⟩ := t.2
    have h3 := congrArg (fun x : acrisQ K p m => (x : 𝔸 ⧸ kerAway K p ^ m)) ht
    simp only [NegMemClass.coe_neg, SubringClass.coe_natCast, SubmonoidClass.coe_pow,
      MulMemClass.coe_mul] at h3
    rw [embedding₂, AdicCompletion.extendRingHom_of, coe_iotaZero, ← hst] at h3
    refine ⟨-s, neg_mem hs, ?_⟩
    have h4 : Ideal.Quotient.mk (kerAway K p ^ m) ((yk : 𝔸) - (p : 𝔸) ^ k * (-s)) = 0 := by
      rw [map_sub, map_mul, map_pow, map_natCast, map_neg, mul_neg, sub_neg_eq_add, ← h3,
        add_neg_cancel]
    rw [mk_eq_zero_iff] at h4
    have h5 : (yk : 𝔸) - (p : 𝔸) ^ k * (-s) =
        (p : 𝔸) ^ k * (↑(hu.unit⁻¹ ^ k) * (yk : 𝔸) - -s) := by
      rw [mul_sub, ← mul_assoc, Units.val_pow_eq_pow_val, ← mul_pow, IsUnit.mul_val_inv, one_pow,
        one_mul]
    rw [h5] at h4
    exact ((hu.pow k).dvd_mul_left).1 h4
  · rw [← mul_assoc, Units.val_pow_eq_pow_val, ← mul_pow, IsUnit.mul_val_inv, one_pow, one_mul]
end GroundTheory.PAdicHodge.ACris

private abbrev p2mImportedClaim.{p2mUniv0} : Prop := type_of% @p2mImportedProof.{p2mUniv0}
theorem _root_.solution.{p2mUniv0} : p2mImportedClaim.{p2mUniv0} := @p2mImportedProof.{p2mUniv0}
