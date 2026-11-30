-- Prove2me | solution 1 for LateralTheory.E.DiagonalComparison.LeafCompare_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T20:58:21.267895+00:00
-- url     : https://prove2.me/submissions/a663880e-ed9d-44f9-ba3b-a93bfa981221

import Definitions.hex_c4.hex_59.Def_Development_EtaleCohomology_EtaleSheaves_LeafSSCut
import Definitions.hex_1c.hex_45.Def_Development_EtaleCohomology_EtaleSheaves_DiagonalComparison
import Theorems.hex_1c.hex_ea.Thm_LateralTheory_E_DiagonalComparison_hkpull_comp
import Theorems.hex_cc.hex_fc.Thm_LateralTheory_E_DiagonalComparison_diag_aug
import Theorems.hex_fe.hex_cf.Thm_LateralTheory_E_DiagonalComparison_etale_chains_degree_zero_inclusion_factors_through_cech_diagonal

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC CochainComplex CochainComplex.HomComplex
open LateralTheory LateralTheory.E LateralTheory.E.DiagonalComparison
namespace LateralTheory.E.DiagonalComparison
theorem _root_.solution : LateralTheory.E.LeafSSCut.LeafCompare := by
  intro _ R _ F Y X f n hE _
  have key : ∀ x, pull R (sch.map f) F n x = 0 →
      HK.pull R (LateralTheory.E.LeafSSCut.incl0 ((chains R).obj (cech f))) F n (pull R (cechAug f) F n x) = 0 := by
    intro x hx
    rw [← etale_chains_degree_zero_inclusion_factors_through_cech_diagonal f, hkpull_comp, hkpull_comp]
    have h0 : HK.pull R ((chains R).map (diag f)) F n (pull R (cechAug f) F n x) = 0 := by
      rw [← hx, ← diag_aug f, pull_comp]; rfl
    rw [h0, map_zero, map_zero]
  let φ : (pull R (sch.map f) F n).ker →
      (HK.pull R (LateralTheory.E.LeafSSCut.incl0 ((chains R).obj (cech f))) F n).ker :=
    fun x => ⟨pull R (cechAug f) F n x.1, AddMonoidHom.mem_ker.2 (key x.1 (AddMonoidHom.mem_ker.1 x.2))⟩
  have hφ : Function.Injective φ := by
    intro x y hxy
    apply Subtype.ext
    exact (hE n).1 (congrArg Subtype.val hxy)
  exact Finite.of_injective φ hφ
end LateralTheory.E.DiagonalComparison
