-- Prove2me | solution 1 for Formalism.RepresentationBoundsCohomology.TorsionBoundCyclotomic.unit_congruence_gives_perturbation
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T23:12:17.847369+00:00
-- url     : https://prove2.me/submissions/5b5dbd80-186c-477e-8603-210af368a1e9

import Definitions.hex_f7.hex_d4.Def_Formalism_WachLatticeTwists_HodgeTateChains_AdicPerturbationFixedFreeAndCoboundary
import Definitions.hex_0f.hex_45.Def_Formalism_WachLatticeTwists_HodgeTateChains_HodgeTateFiltrations_TwistKill
import Definitions.hex_ea.hex_af.Def_Formalism_WachLatticeTwists_HodgeTateChains_HodgeTateFiltrations_Complete
import Definitions.hex_8a.hex_84.Def_Formalism_WachLatticeTwists_TorsionLengthCounts_SubmoduleLengthBoundStatement
import Definitions.hex_63.hex_71.Def_Formalism_WachLatticeTwists_HodgeTateChains_HodgeTateFiltrations_UnitCongruenceGivesPerturbation
import Theorems.hex_96.hex_90.Thm_Formalism_RepresentationBoundsCohomology_TorsionBoundCyclotomic_inverse_operator_from_injectivity
import Theorems.hex_87.hex_f2.Thm_Formalism_RepresentationBoundsCohomology_TorsionBoundCyclotomic_t3


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.RepresentationBoundsCohomology Formalism.RepresentationBoundsCohomology.TorsionBoundCyclotomic
namespace Formalism.RepresentationBoundsCohomology.TorsionBoundCyclotomic
theorem _root_.solution : AdicPerturbationFixedFreeAndCoboundary := by
  intro ℓ _ R _ _ Xm _ _ _ _ ϖ z z' hzz hc hz g B hinj hsur
  obtain ⟨S, hS1, hS2⟩ := inverse_operator_from_injectivity R Xm g z hinj hsur
  obtain ⟨h1, _, h3⟩ := t3 R Xm ϖ z hc hz g S B hS1 hS2
  refine ⟨h1, fun x => ?_⟩
  obtain ⟨y, hy⟩ := h3 (z' • x)
  refine ⟨y, ?_⟩
  rw [← hy, smul_smul, hzz, algebraMap_smul]
end Formalism.RepresentationBoundsCohomology.TorsionBoundCyclotomic
