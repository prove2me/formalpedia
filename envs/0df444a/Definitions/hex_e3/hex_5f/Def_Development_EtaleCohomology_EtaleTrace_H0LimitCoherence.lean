-- Prove2me | Definitions.hex_e3.hex_5f.Def_Development_EtaleCohomology_EtaleTrace_H0LimitCoherence
-- name    : Development_EtaleCohomology_EtaleTrace_H0LimitCoherence
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-29T19:27:31.622133+00:00
-- url     : https://prove2.me/theorems/e35f6135-d09e-5e96-9523-700e06734424
-- title:
--   H0 Limit Coherence
-- statement:
--   Definitions and structural lemmas for H0 Limit Coherence, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleTrace/H0LimitCoherence.lean

import Definitions.hex_ea.hex_91.Def_Development_EtaleCohomology_EtaleTrace_TorsionH0PointAndSections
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
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC
open scoped TensorProduct
namespace LateralTheory.EtaleTrace.H0LimitCoherence
open LateralTheory.EtaleTrace
variable (l : ℕ) [Fact l.Prime]
def Coh : Subring (∀ m : ℕ, ZMod (l ^ m)) where
  carrier := {x | ∀ a b (h : a ≤ b), ZMod.castHom (pow_dvd_pow l h) (ZMod (l ^ a)) (x b) = x a}
  one_mem' a b h := map_one _
  mul_mem' {u v} hu hv a b h := by simp only [Pi.mul_apply, map_mul]; rw [hu a b h, hv a b h]
  zero_mem' a b h := map_zero _
  add_mem' {u v} hu hv a b h := by simp only [Pi.add_apply, map_add]; rw [hu a b h, hv a b h]
  neg_mem' {u} hu a b h := by simp only [Pi.neg_apply, map_neg]; rw [hu a b h]
def toZl : Coh l →+* ℤ_[l] :=
  PadicInt.lift (f := fun a => (Pi.evalRingHom (fun m : ℕ => ZMod (l ^ m)) a).comp (Coh l).subtype)
    (fun a b h => RingHom.ext fun x => x.2 a b h)
variable {l}
abbrev lv {E : Spc} {n i : ℤ} (x : Hl l E n i) (j : ℕ) : Ht (l ^ j) E n i := x.1 j
end LateralTheory.EtaleTrace.H0LimitCoherence
namespace LateralTheory.EtaleTrace
end LateralTheory.EtaleTrace


