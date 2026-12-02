-- Prove2me | solution 1 for LateralTheory.E.FiltrationLevelInjectivity.LevelInj_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-02T16:39:29.75418+00:00
-- url     : https://prove2.me/submissions/56f25937-4557-4bbc-b0de-5154c2988f6c

import Definitions.hex_68.hex_75.Def_Development_EtaleCohomology_EtaleSheaves_RelDescPf
import Definitions.hex_aa.hex_14.Def_Development_EtaleCohomology_EtaleSheaves_FiltrationLevelInjectivity
import Theorems.hex_e2.hex_a5.Thm_LateralTheory_E_FiltrationLevelInjectivity_iN_aug
import Theorems.hex_f2.hex_5b.Thm_LateralTheory_E_FiltrationLevelInjectivity_iN_app_zero_iso
import Theorems.hex_12.hex_58.Thm_LateralTheory_E_FiltrationLevelInjectivity_gN_aug
import Theorems.hex_06.hex_4a.Thm_LateralTheory_E_FiltrationLevelInjectivity_gN_iN

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite Simplicial GlobalTheory.EtC LateralTheory.E.t_E3Cut LateralTheory.E.StalkCut LateralTheory.E.LeafGhostCut
open LateralTheory LateralTheory.E LateralTheory.E.FiltrationLevelInjectivity
namespace LateralTheory.E.FiltrationLevelInjectivity
theorem _root_.solution (hF : Filt) (hL : LvlRel) : LateralTheory.E.RelDescPf.LevelInj := by
  intro hH q _ i n A Y φ hq P hP hE hB D d hD Y' w φ' hpo E e Y'' u φ'' he hs hPE hpo'
  refine ⟨gN φ' e u φ'' hpo'.w, gN_aug _ _ _ _ _, iN (Spec.map e), iN (Spec.map u), gN_iN _ _ _ _ _,
    iN_aug _, iN_aug _, ?_⟩
  exact hF hH (ZMod q) (tw q i) n (gN φ' e u φ'' hpo'.w) (yoneda.map (Spec.map φ'')) (iN (Spec.map e))
    (iN (Spec.map u)) (gN_iN _ _ _ _ _) (iN_app_zero_iso _) (iN_app_zero_iso _)
    (hL hH q i n φ hq P hP hE hB D d hD Y' w φ' hpo E e Y'' u φ'' he hs hPE hpo')
end LateralTheory.E.FiltrationLevelInjectivity
