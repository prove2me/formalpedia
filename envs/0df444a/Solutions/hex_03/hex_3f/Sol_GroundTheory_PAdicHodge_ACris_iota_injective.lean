-- Prove2me | solution 1 for GroundTheory.PAdicHodge.ACris.iota_injective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T07:02:27.482371+00:00
-- url     : https://prove2.me/submissions/0496c6c6-77c9-48c2-989a-e50a646ded81

import Mathlib
import Definitions.hex_8c.hex_21.Def_GroundTheory_PAdicHodge_ACrisBdR
import Definitions.hex_cc.hex_01.Def_GroundTheory_PAdicHodge_ACrisBdRInj
import Theorems.hex_c4.hex_a4.Thm_GroundTheory_PAdicHodge_ACris_span_p_pow_map
import Theorems.hex_09.hex_1f.Thm_GroundTheory_PAdicHodge_ACris_exists_eq_pow_mul_of_iota_eq_zero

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
theorem _root_.solution : Function.Injective (iota K p) := by
  rw [injective_iff_map_eq_zero]
  intro y hy
  refine IsHausdorff.haus' (I := Ideal.span {(p : ACris K p)}) y fun k => ?_
  rw [SModEq.sub_mem, sub_zero, smul_eq_mul, Ideal.mul_top, ← span_p_pow_map]

  obtain ⟨yk, hyk⟩ := Ideal.Quotient.mk_surjective
    (_root_.AdicCompletion.evalₐ (Ideal.span {(p : ACrisZero K p)}) k y)
  have hker : y - _root_.AdicCompletion.of _ _ yk ∈
      (Ideal.span {(p : ACrisZero K p)} ^ k).map
        (algebraMap (ACrisZero K p) (ACris K p)) := by
    rw [← ker_adicCompletion_evalₐ (Submodule.fg_span_singleton _), RingHom.mem_ker]
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_sub]
    rw [← hyk]
    exact sub_eq_zero.2 (_root_.AdicCompletion.evalₐ_of _ k yk).symm
  obtain ⟨z, hz, hzk⟩ := exists_eq_pow_mul_of_iota_eq_zero hy hker
  have hyk' : yk ∈ Ideal.span {(p : ACrisZero K p)} ^ k := by
    rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
    exact ⟨⟨z, hz⟩, Subtype.ext (by simpa using hzk)⟩
  have := add_mem hker (Ideal.mem_map_of_mem (algebraMap (ACrisZero K p) (ACris K p)) hyk')
  rwa [show (algebraMap (ACrisZero K p) (ACris K p)) yk = _root_.AdicCompletion.of _ _ yk from rfl,
    sub_add_cancel] at this
end GroundTheory.PAdicHodge.ACris
