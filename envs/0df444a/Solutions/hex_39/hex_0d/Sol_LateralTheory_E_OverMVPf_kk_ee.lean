-- Prove2me | solution 1 for LateralTheory.E.OverMVPf.kk_ee
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T07:02:01.949986+00:00
-- url     : https://prove2.me/submissions/76878790-56e1-4f79-b094-88a7b4f20ca3

import Definitions.hex_5e.hex_77.Def_Development_EtaleCohomology_EtaleSheaves_InjStepPf
import Definitions.hex_fc.hex_52.Def_Development_EtaleCohomology_EtaleSheaves_OverMVPf
import Theorems.hex_8d.hex_73.Thm_LateralTheory_E_OverMVPf_kk_l
import Theorems.hex_96.hex_6e.Thm_LateralTheory_E_OverMVPf_kk_r

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC LateralTheory.E.t_E2Cut LateralTheory.E.ZLGPf LateralTheory.E.ZarIndPf LateralTheory.E.InjStepPf
open LateralTheory LateralTheory.E LateralTheory.E.OverMVPf
variable {X S : Scheme.{0}}
namespace LateralTheory.E.OverMVPf
theorem _root_.solution (p : X ⟶ S) (V W : S.Opens) : kk p V W ≫ ee p V W = 𝟙 _ := by
  apply pullback.hom_ext
  · rw [Category.assoc, ee, pullback.lift_fst, kk_l, Category.id_comp]
  · rw [Category.assoc, ee, pullback.lift_snd, kk_r, Category.id_comp]
end LateralTheory.E.OverMVPf
