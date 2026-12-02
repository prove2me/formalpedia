-- Prove2me | solution 1 for LateralTheory.E.IECompPf.IEComp_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-02T09:43:57.978413+00:00
-- url     : https://prove2.me/submissions/fe1c315e-e50a-4229-b6c9-138f2a5fd680

import Definitions.hex_8a.hex_e6.Def_Development_EtaleCohomology_EtaleSheaves_EtaleBaseChangeFractionFieldIndEtaleOverPolynomi
import Definitions.hex_f0.hex_1b.Def_Development_EtaleCohomology_EtaleSheaves_IECompPf
import Theorems.hex_d8.hex_a4.Thm_LateralTheory_E_IECompPf_et_comp
import Theorems.hex_4b.hex_1d.Thm_LateralTheory_E_IECompPf_et_cobase
import Theorems.hex_ae.hex_7a.Thm_LateralTheory_E_IECompPf_et_fp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits
open LateralTheory LateralTheory.E LateralTheory.E.IECompPf
open LateralTheory.E.t_E3Cut
namespace LateralTheory.E.IECompPf
theorem _root_.solution (h1 : UnderFA) (h2 : EtSpreads) : IEComp := by
  intro A B C f g hf hg
  have : ∀ X : CommRingCat.{0}, IsFinitelyAccessibleCategory.{0} (Under X) := h1
  have : MorphismProperty.PreIndSpreads.{0} Et := h2
  have := et_comp
  have := et_cobase
  have := MorphismProperty.IsStableUnderComposition.ind_of_preIndSpreads (P := Et) et_fp
  exact this.comp_mem f g hf hg
end LateralTheory.E.IECompPf
