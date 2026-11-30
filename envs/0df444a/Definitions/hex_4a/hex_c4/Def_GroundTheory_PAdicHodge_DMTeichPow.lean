-- Prove2me | Definitions.hex_4a.hex_c4.Def_GroundTheory_PAdicHodge_DMTeichPow
-- name    : GroundTheory_PAdicHodge_DMTeichPow
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T18:46:19.198143+00:00
-- url     : https://prove2.me/theorems/4ac4d96a-ab54-5dd1-9645-28b7376c9369
-- title:
--   DMTeich Pow
-- statement:
--   Definitions and structural lemmas for DMTeich Pow, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/DMTeichPow.lean

import Mathlib
import Definitions.hex_01.hex_df.Def_GroundTheory_PAdicHodge_ExistsWeightLeOfConvergesAt
import Definitions.hex_60.hex_9e.Def_GroundTheory_PAdicHodge_ExtRobbaDMLinear
import Theorems.hex_62.hex_ab.Thm_GroundTheory_PAdicHodge_Robba_coeff_single
import Theorems.hex_c4.hex_28.Thm_GroundTheory_PAdicHodge_Robba_single_zero_one
import Theorems.hex_f1.hex_68.Thm_GroundTheory_PAdicHodge_TeichLift_coeff_ofCoeff
import Theorems.hex_cc.hex_81.Thm_GroundTheory_PAdicHodge_TeichLift_coeff_zero_elem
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
attribute [local simp] GroundTheory.PAdicHodge.TeichLift.coeff_ofCoeff
attribute [local simp] GroundTheory.PAdicHodge.TeichLift.coeff_zero_elem
attribute [local simp] P2M_GroundTheory_PAdicHodge_TeichLift_coeff___mul_zero_c24e500c7aa0


set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
set_option linter.unusedSectionVars false
namespace GroundTheory.PAdicHodge
namespace TeichLift
open UniformSpace
variable {p : ℕ} [hp : Fact p.Prime] {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L]
  [CharP L p] [PerfectRing L p] {Γ : Type*} [CommRing Γ] {T : TeichLift p L Γ}
namespace TeichFrob
def id (T : TeichLift p L Γ) : T.TeichFrob where
  φ := RingEquiv.refl Γ
  a := 0
  red_φ x := by simp
  u := 1
  φ_π := by simp
  u_mem_int := one_mem _
  norm_red_u := by simp
  map_int _ hx := hx
  symm_map_int _ hx := hx
def comp (F G : T.TeichFrob) : T.TeichFrob where
  φ := G.φ.trans F.φ
  a := F.a + G.a
  red_φ x := by
    simp only [RingEquiv.trans_apply, F.red_φ, G.red_φ, ← pow_mul, pow_add, mul_comm]
  u := F.u * F.φ G.u
  φ_π := by
    simp only [RingEquiv.trans_apply, G.φ_π, map_mul, F.φ_π]
    ring
  u_mem_int := mul_mem F.u_mem_int (F.map_int _ G.u_mem_int)
  norm_red_u := by
    rw [map_mul, norm_mul, F.norm_red_u, F.red_φ, norm_pow, G.norm_red_u, one_pow, one_mul]
  map_int x hx := F.map_int _ (G.map_int _ hx)
  symm_map_int x hx := G.symm_map_int _ (F.symm_map_int _ hx)
variable (F G : T.TeichFrob)
def pow : ℕ → T.TeichFrob
  | 0 => id T
  | d + 1 => F.comp (pow d)
end TeichFrob
end TeichLift
end GroundTheory.PAdicHodge


