-- Prove2me | solution 3 for GroundTheory.LocalField.Abstract.coe_norm
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:38:35.679205+00:00
-- url     : https://prove2.me/submissions/aa42dc84-7a45-4591-b3a2-35a920f589b3

import Mathlib
import Definitions.hex_e8.hex_d0.Def_GroundTheory_LocalFields_AbstractLocalReciprocity_ProfiniteInteger
import Definitions.hex_39.hex_77.Def_GroundTheory_LocalFields_AbstractLocalReciprocity_ExistsOpenSubgroupMemFixedModule
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.LocalField GroundTheory.LocalField.Abstract
variable {G : Type*} [Group G] (A : Type*) [CommGroup A] [MulDistribMulAction G A]
variable (K L : Subgroup G)
variable {A K L}
variable (A K L)
variable [(L.subgroupOf K).FiniteIndex]
variable {A K L}
theorem solution (a : fixedModule A L) :
    (norm A K L a : A) = ∏ᶠ q, cosetSMul A K L a q := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold cosetSMul; first | rfl | simp_all | ring | omega | grind | aesop)
