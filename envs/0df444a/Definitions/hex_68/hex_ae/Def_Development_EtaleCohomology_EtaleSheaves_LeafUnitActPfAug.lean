-- Prove2me | Definitions.hex_68.hex_ae.Def_Development_EtaleCohomology_EtaleSheaves_LeafUnitActPfAug
-- name    : Development_EtaleCohomology_EtaleSheaves_LeafUnitActPfAug
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-29T19:52:12.99243+00:00
-- url     : https://prove2.me/theorems/68ae8961-b868-5a99-bac8-9c77e495d938
-- title:
--   Leaf Unit Act Pf Aug
-- statement:
--   Definitions and structural lemmas for Leaf Unit Act Pf Aug, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafUnitActPfAug.lean

import Definitions.hex_1c.hex_b5.Def_Development_EtaleCohomology_EtaleSheaves_LeafUnitActPf
import Theorems.hex_cd.hex_83.Thm_GroundTheory_GroupCoh_cupCochainsTensor_tmul
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_17.hex_c3.Thm_GroundTheory_ProfCoh_nestedLinearEquiv_apply
import Theorems.hex_9d.hex_3e.Thm_P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
import Theorems.hex_2f.hex_46.Thm_P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.GroupCoh.cupCochainsTensor_tmul
attribute [local simp] GroundTheory.ProfCoh.isDiscreteRep_apply
attribute [local simp] GroundTheory.ProfCoh.mem_stabilizer
attribute [local simp] GroundTheory.ProfCoh.nestedLinearEquiv_apply
attribute [local simp] P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
attribute [local simp] P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6


set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
namespace LateralTheory.E.LeafUnitActPfAug
def sumC (q : ℕ) (A : Type) [CommRing A] : (Prim q A →₀ ULift.{1} (ZMod q)) →ₗ[ULift.{1} (ZMod q)] ULift.{1} (ZMod q) :=
  Finsupp.linearCombination _ (fun _ => 1)
theorem twRel_zero_le (q : ℕ) (A : Type) [CommRing A] : twRel q 0 A ≤ LinearMap.ker (sumC q A) := by
  refine Submodule.span_le.2 ?_
  rintro x ⟨ζ, ξ, a, -, rfl⟩
  simp [sumC]
  exact sub_self _
def aug (q : ℕ) (A : Type) [CommRing A] :
    ((Prim q A →₀ ULift.{1} (ZMod q)) ⧸ twRel q 0 A) →ₗ[ULift.{1} (ZMod q)] ULift.{1} (ZMod q) :=
  (twRel q 0 A).liftQ (sumC q A) (twRel_zero_le q A)
end LateralTheory.E.LeafUnitActPfAug
namespace LateralTheory.E.LeafUnitActPfAug
open LateralTheory.E.CupProductRingLaws
end LateralTheory.E.LeafUnitActPfAug


