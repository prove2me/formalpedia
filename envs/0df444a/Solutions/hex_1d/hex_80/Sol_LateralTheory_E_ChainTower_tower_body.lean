-- Prove2me | solution 1 for LateralTheory.E.ChainTower.tower_body
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T21:16:43.0872+00:00
-- url     : https://prove2.me/submissions/941a3a9d-df7b-4d74-814d-e2b3c6f4b782

import Definitions.hex_a7.hex_76.Def_Development_EtaleCohomology_EtaleSheaves_LeafLevelPf
import Definitions.hex_18.hex_69.Def_Development_EtaleCohomology_EtaleSheaves_LeafRelPf
import Definitions.hex_a5.hex_b6.Def_Development_EtaleCohomology_EtaleSheaves_ChainTower
import Theorems.hex_13.hex_58.Thm_LateralTheory_E_ChainTower_sub_iff_Rl
import Theorems.hex_09.hex_1f.Thm_LateralTheory_E_ChainTower_El_iso
import Theorems.hex_a0.hex_56.Thm_LateralTheory_E_ChainTower_tower
import Theorems.hex_f8.hex_16.Thm_LateralTheory_E_ChainTower_El_of_single
import Theorems.hex_78.hex_cc.Thm_LateralTheory_E_ChainTower_chains_zero
import Theorems.hex_d3.hex_2a.Thm_LateralTheory_E_ChainTower_res_zero
import Theorems.hex_b7.hex_e5.Thm_LateralTheory_E_ChainTower_chains_nat

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC LateralTheory.E.LeafRelPf
open LateralTheory LateralTheory.E LateralTheory.E.ChainTower
universe v u
variable {C : Type u} [Category.{v} C] [Preadditive C]
namespace LateralTheory.E.ChainTower
theorem _root_.solution (R : Type) [CommRing R] (F : Shv R) (c : ℤ) {E E' : Spc} (f : E ⟶ E')
    (h : ∀ p : ℕ, ∀ n : ℤ, n < c - p →
      Subsingleton (HK R (LateralTheory.E.LeafLevelPf.cone0 R (f.app (op (SimplexCategory.mk p)))) F n))
    (n : ℤ) (hn : n < c) : Subsingleton (HK R (mappingCone ((chains R).map f)) F n) := by
  refine (sub_iff_Rl _ (res R F) (n - 2) (n - 1) n (by omega) (by omega)).2 ?_
  refine tower _ _ (res_zero R F) (chains_zero R E) (chains_zero R E') _ _ _ (by omega) (by omega) (fun p => ?_)
  refine El_iso (chainsXIso R E p) (chainsXIso R E' p) (chains_nat R f p) _ _ _ _ ?_
  refine El_of_single _ _ _ _ _ (by omega) (by omega) ?_
  exact (sub_iff_Rl _ (res R F) _ _ _ (by omega) (by omega)).1 (h p _ (by omega))
end LateralTheory.E.ChainTower
