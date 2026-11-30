-- Prove2me | solution 1 for LateralTheory.E.TorSecPf.liftF
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T20:08:11.126733+00:00
-- url     : https://prove2.me/submissions/83e4afb4-8e24-46ce-acda-0656991a7025

import Definitions.hex_f1.hex_a1.Def_Development_EtaleCohomology_EtaleSheaves_LCSplitPf
import Definitions.hex_14.hex_9b.Def_Development_EtaleCohomology_EtaleSheaves_TorSecPf
import Theorems.hex_01.hex_ad.Thm_LateralTheory_E_TorSecPf_loc_surj
import Theorems.hex_b3.hex_31.Thm_LateralTheory_E_TorSecPf_mem_tor
import Theorems.hex_43.hex_27.Thm_LateralTheory_E_TorSecPf_rL_alg
import Theorems.hex_58.hex_cb.Thm_LateralTheory_E_TorSecPf_rR_alg
import Theorems.hex_2d.hex_0a.Thm_LateralTheory_E_TorSecPf_twist_inv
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
open LateralTheory.E.t_E1Cut LateralTheory.E.LCSplitPf
open LateralTheory LateralTheory.E LateralTheory.E.TorSecPf
variable {q : ℕ} [NeZero q] {S : Type} [CommRing S] {f g : S} {ε : ZMod q → Localization.Away (f * g)}
  (hε : CompleteOrthogonalIdempotents ε)
include hε
namespace LateralTheory.E.TorSecPf
theorem _root_.solution (k : ZMod q) : ∃ (N : ℕ) (t : Tor f g hε),
    (t : Amb f g q).1 = Pi.single k (algebraMap S (Localization.Away f) f ^ N) := by
  classical
  let x : ZMod q → Localization.Away f := Pi.single k 1
  let w : ZMod q → Localization.Away (f * g) := fun m => ∑ d, ε d * rL f g (x (m - d))
  have hw : ∀ j, ∑ c, ε c * w (j + c) = rL f g (x j) := fun j => twist_inv hε (fun i => rL f g (x i)) j
  choose n y hy using fun m => loc_surj g f (mul_comm g f) (rR f g) rR_alg (w m)
  have hle : ∀ m, n m ≤ ∑ m, n m := fun m => Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ m)
  let y' : ZMod q → Localization.Away g := fun m => algebraMap S _ f ^ (∑ m, n m - n m) * y m
  have hy' : ∀ m, rR f g (y' m) = algebraMap S _ f ^ (∑ m, n m) * w m := by
    intro m
    simp only [y', map_mul, map_pow, rR_alg, ← hy m]
    rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel (hle m)]
  have hmem : ((fun j => algebraMap S _ f ^ (∑ m, n m) * x j, y') : Amb f g q) ∈ Tor f g hε := by
    rw [mem_tor]
    intro j
    simp only [hy', map_mul, map_pow, rL_alg]
    rw [← hw j, Finset.mul_sum]
    exact Finset.sum_congr rfl fun c _ => by ring
  refine ⟨∑ m, n m, ⟨_, hmem⟩, ?_⟩
  funext j
  show algebraMap S _ f ^ (∑ m, n m) * x j = _
  by_cases h : j = k
  · subst h; simp [x]
  · simp [x, Pi.single_apply, h]
end LateralTheory.E.TorSecPf
