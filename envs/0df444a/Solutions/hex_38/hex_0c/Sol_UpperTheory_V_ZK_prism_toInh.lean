-- Prove2me | solution 1 for UpperTheory.V.ZK.prism_toInh
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T16:03:14.307246+00:00
-- url     : https://prove2.me/submissions/261028a8-93b8-4cee-bf2c-a115521161e3

import Definitions.hex_d0.hex_4e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_ClassCounting_HasVal
import Definitions.hex_8e.hex_f9.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_ClassCounting_ToInhPartialProd
import Theorems.hex_b9.hex_19.Thm_UpperTheory_V_ZK_cone_single
import Theorems.hex_02.hex_02.Thm_UpperTheory_V_ZK_hmap_single
import Theorems.hex_a5.hex_28.Thm_UpperTheory_V_ZK_ch_ext
import Theorems.hex_6e.hex_72.Thm_UpperTheory_V_ZK_hprism_single
import Theorems.hex_98.hex_89.Thm_UpperTheory_V_ZK_toInh_single
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] UpperTheory.V.ZK.cone_single
attribute [local simp] UpperTheory.V.ZK.hmap_single
attribute [local simp] UpperTheory.V.ZK.toInh_single

set_option autoImplicit false
noncomputable section
open UpperTheory UpperTheory.V UpperTheory.V.ZK
variable (A : Type) [CommRing A] {G : Type}
variable [Group G]
namespace UpperTheory.V.ZK
theorem _root_.solution (k : G) (n : ℕ) (y : Ch A G (n + 1)) :
    prism A k n (toInh A G n y) = toInh A G (n + 1) (hprism A (· * k) (n + 1) y) := by
  refine ch_ext A (f := (prism A k n).comp (toInh A G n))
    (g := (toInh A G (n + 1)).comp (hprism A (· * k) (n + 1))) (fun x => ?_) y
  simp only [LinearMap.comp_apply, toInh_single, hprism_single, one_smul, map_sum, map_smul, prism,
    Finsupp.linearCombination_single]
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 2
  funext j
  have h1 : ∀ (q : Fin (n + 2)) (r : Fin (n + 1)), (q : ℕ) ≤ i → (r : ℕ) = q → pv (· * k) i x q = x r := by
    intro q r h hr
    rw [pv, if_pos h, Fin.predAbove_of_le_castSucc _ _ h]
    exact congrArg x (Fin.ext hr.symm)
  have h2 : ∀ (q : Fin (n + 2)) (r : Fin (n + 1)), (i : ℕ) < q → (r : ℕ) + 1 = q → pv (· * k) i x q = x r * k := by
    intro q r h hr
    rw [pv, if_neg (not_le.mpr h), Fin.predAbove_of_castSucc_lt _ _ h]
    exact congrArg (fun t => x t * k) (Fin.ext (by simp; omega))
  refine Fin.succAboveCases i ?_ (fun j => ?_) j
  · rw [Fin.insertNth_apply_same, h1 _ i (by simp) (by simp), h2 _ i (by simp) (by simp)]
    group
  · rw [Fin.insertNth_apply_succAbove]
    split_ifs with h
    · rw [Fin.succAbove_of_castSucc_lt _ _ h, h1 _ j.castSucc (by simp; omega) (by simp),
        h1 _ j.succ (by simp; omega) (by simp)]
    · rw [Fin.succAbove_of_le_castSucc _ _ (not_lt.mp h), h2 _ j.castSucc (by simp; omega) (by simp),
        h2 _ j.succ (by simp; omega) (by simp)]
      group
end UpperTheory.V.ZK
