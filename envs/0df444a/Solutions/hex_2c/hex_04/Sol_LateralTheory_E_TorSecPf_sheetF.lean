-- Prove2me | solution 1 for LateralTheory.E.TorSecPf.sheetF
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T20:13:44.825388+00:00
-- url     : https://prove2.me/submissions/ba0cd3d9-d12f-4f02-8064-837de6be4b02

import Definitions.hex_f1.hex_a1.Def_Development_EtaleCohomology_EtaleSheaves_LCSplitPf
import Definitions.hex_14.hex_9b.Def_Development_EtaleCohomology_EtaleSheaves_TorSecPf
import Theorems.hex_c7.hex_59.Thm_LateralTheory_E_TorSecPf_killF
import Theorems.hex_b4.hex_ec.Thm_LateralTheory_E_TorSecPf_idem_family
import Theorems.hex_19.hex_95.Thm_LateralTheory_E_TorSecPf_uniformF
import Theorems.hex_65.hex_73.Thm_LateralTheory_E_TorSecPf_coe_sum_tor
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
theorem _root_.solution (s : Tor f g hε →+* S) (hs : ∀ a, s (torMap f g hε a) = a) :
    ∃ (N : ℕ) (t : ZMod q → Tor f g hε) (δ : ZMod q → Localization.Away f), CompleteOrthogonalIdempotents δ ∧
      (∀ k, (t k : Amb f g q).1 = Pi.single k (algebraMap S (Localization.Away f) f ^ N)) ∧
      ∀ k, algebraMap S _ (s (t k)) = algebraMap S (Localization.Away f) f ^ N * δ k := by
  classical
  obtain ⟨N, t, ht⟩ := uniformF hε (f := f) (g := g)
  have hs' : ∀ x : Tor f g hε, (x : Amb f g q).1 = 0 → algebraMap S (Localization.Away f) (s x) = 0 := killF hε s hs
  obtain ⟨δ, hδ, hσ⟩ := idem_family (algebraMap S (Localization.Away f) f) (IsLocalization.Away.algebraMap_isUnit f) N
    (fun k => algebraMap S _ (s (t k)))
    (fun k => by
      have := hs' (t k * t k - torMap f g hε (f ^ N) * t k) (by
        show (t k : Amb f g q).1 * (t k : Amb f g q).1 - (fun _ => algebraMap S _ (f ^ N)) * (t k : Amb f g q).1 = 0
        rw [ht k]; funext i; by_cases h : i = k <;> simp [Pi.single_apply, h])
      rw [map_sub, map_mul, map_mul, hs, map_sub, map_mul, map_mul, map_pow, sub_eq_zero] at this
      exact this)
    (fun j k hjk => by
      have := hs' (t j * t k) (by
        show (t j : Amb f g q).1 * (t k : Amb f g q).1 = 0
        rw [ht j, ht k]; funext i
        by_cases h : i = j
        · subst h; simp [Pi.single_apply, hjk]
        · simp [Pi.single_apply, h])
      rwa [map_mul, map_mul] at this)
    (by
      have := hs' (∑ k, t k - torMap f g hε (f ^ N)) (by
        show ((∑ k, t k : Tor f g hε) : Amb f g q).1 - (fun _ => algebraMap S _ (f ^ N)) = 0
        rw [coe_sum_tor, Prod.fst_sum]; simp only [ht]; funext i
        simp [Finset.sum_apply, Pi.single_apply])
      rw [map_sub, hs, map_sub, map_sum, map_sum, map_pow, sub_eq_zero] at this
      exact this)
  exact ⟨N, t, δ, hδ, ht, hσ⟩
end LateralTheory.E.TorSecPf
