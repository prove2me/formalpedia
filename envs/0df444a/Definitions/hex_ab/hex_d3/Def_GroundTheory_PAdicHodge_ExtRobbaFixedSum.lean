-- Prove2me | Definitions.hex_ab.hex_d3.Def_GroundTheory_PAdicHodge_ExtRobbaFixedSum
-- name    : GroundTheory_PAdicHodge_ExtRobbaFixedSum
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T18:47:01.756811+00:00
-- url     : https://prove2.me/theorems/abd3cb50-2b92-54d3-a6ab-134de1cd72b6
-- title:
--   Ext Robba Fixed Sum
-- statement:
--   Definitions and structural lemmas for Ext Robba Fixed Sum, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExtRobbaFixedSum.lean

import Mathlib
import Definitions.hex_68.hex_b4.Def_GroundTheory_PAdicHodge_ExtRobbaPointEval
import Definitions.hex_01.hex_df.Def_GroundTheory_PAdicHodge_ExistsWeightLeOfConvergesAt
import Theorems.hex_62.hex_ab.Thm_GroundTheory_PAdicHodge_Robba_coeff_single
import Theorems.hex_c4.hex_28.Thm_GroundTheory_PAdicHodge_Robba_single_zero_one
import Theorems.hex_cb.hex_b1.Thm_GroundTheory_PAdicHodge_TeichLift_coe_ptElt
import Theorems.hex_f1.hex_68.Thm_GroundTheory_PAdicHodge_TeichLift_coeff_ofCoeff
import Theorems.hex_cc.hex_81.Thm_GroundTheory_PAdicHodge_TeichLift_coeff_zero_elem
import Theorems.hex_7d.hex_b9.Thm_GroundTheory_PAdicHodge_TeichLift_exists_radii_of_mem_uniformity
import Theorems.hex_8a.hex_9e.Thm_P2M_GroundTheory_PAdicHodge_TeichLift_coeff___mul_zero_c24e500c7aa0
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.PAdicHodge.Robba.coeff_single
attribute [local simp] GroundTheory.PAdicHodge.Robba.single_zero_one
attribute [local simp] GroundTheory.PAdicHodge.TeichLift.coe_ptElt
attribute [local simp] GroundTheory.PAdicHodge.TeichLift.coeff_ofCoeff
attribute [local simp] GroundTheory.PAdicHodge.TeichLift.coeff_zero_elem
attribute [local simp] P2M_GroundTheory_PAdicHodge_TeichLift_coeff___mul_zero_c24e500c7aa0


set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
namespace GroundTheory.PAdicHodge
open Laurent Filter Topology UniformSpace
namespace TeichLift
variable {p : ℕ} [hp : Fact p.Prime] {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L]
  [CharP L p] [PerfectRing L p] {Γ : Type*} [CommRing Γ] (T : TeichLift p L Γ) {ρ0 : Set.Ioo (0 : ℝ) 1}
def smallSubgroup (I : Set (Set.Ioc (0 : ℝ) ρ0)) (hI : I.Finite) (ε : Set.Ioc (0 : ℝ) ρ0 → ℝ)
    (hε : ∀ i, 0 < ε i) : OpenAddSubgroup (T.RobbaExt ρ0) where
  carrier := {x | ∀ i ∈ I, T.extNorm ρ0 i x < ε i}
  zero_mem' := fun i _ => by rw [T.extNorm_zero]; exact hε i
  add_mem' := fun {a b} ha hb i hi =>
    (T.extNorm_add_le i a b).trans_lt (max_lt (ha i hi) (hb i hi))
  neg_mem' := fun {a} ha i hi => by rw [T.extNorm_neg]; exact ha i hi
  isOpen' := by
    have : {x : T.RobbaExt ρ0 | ∀ i ∈ I, T.extNorm ρ0 i x < ε i} =
        ⋂ i ∈ I, {x | T.extNorm ρ0 i x < ε i} := by
      ext x; simp
    rw [this]
    exact hI.isOpen_biInter fun i _ => isOpen_lt (T.continuous_extNorm i) continuous_const
theorem exists_radii_of_mem_nhds_zero {U : Set (T.RobbaExt ρ0)} (hU : U ∈ 𝓝 (0 : T.RobbaExt ρ0)) :
    ∃ I : Set (Set.Ioc (0 : ℝ) ρ0), I.Finite ∧ ∃ ε : Set.Ioc (0 : ℝ) ρ0 → ℝ, (∀ i, 0 < ε i) ∧
      ∀ x : T.RobbaExt ρ0, (∀ i ∈ I, T.extNorm ρ0 i x < ε i) → x ∈ U := by
  obtain ⟨V, hV, hVU⟩ := UniformSpace.mem_nhds_iff.1 hU
  obtain ⟨I, hI, ε, hε, h⟩ := T.exists_radii_of_mem_uniformity hV
  refine ⟨I, hI, ε, hε, fun x hx => hVU ?_⟩
  refine h 0 x fun i hi => ?_
  rw [zero_sub, T.extNorm_neg]; exact hx i hi
instance instNonarchimedeanAddGroupRobbaExt : NonarchimedeanAddGroup (T.RobbaExt ρ0) where
  is_nonarchimedean U hU := by
    obtain ⟨I, hI, ε, hε, h⟩ := T.exists_radii_of_mem_nhds_zero hU
    exact ⟨T.smallSubgroup I hI ε hε, fun x hx => h x hx⟩
variable {T}
end TeichLift
end GroundTheory.PAdicHodge


