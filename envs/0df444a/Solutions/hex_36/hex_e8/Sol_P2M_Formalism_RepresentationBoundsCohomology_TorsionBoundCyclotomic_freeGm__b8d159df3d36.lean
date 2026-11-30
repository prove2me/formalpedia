-- Prove2me | solution 1 for P2M_Formalism_RepresentationBoundsCohomology_TorsionBoundCyclotomic_freeGm__b8d159df3d36
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T08:25:48.663322+00:00
-- url     : https://prove2.me/submissions/1a209234-b80a-44f5-9c8e-c098a4395ef5

import Definitions.hex_ae.hex_05.Def_Formalism_WachLatticeTwists_HodgeTateChains_ProductEqXiPowerSmulOne
import Definitions.hex_8d.hex_36.Def_Formalism_WachLatticeTwists_HodgeTateChains_HodgeTateFiltrations_UnitCongruenceGivesPerturbationStatement
import Definitions.hex_5b.hex_df.Def_Formalism_WachLatticeTwists_HodgeTateChains_HodgeTateFiltrations_CancelRight
import Theorems.hex_a3.hex_9e.Thm_Formalism_RepresentationBoundsCohomology_TorsionBoundCyclotomic_torsAll
import Theorems.hex_4b.hex_99.Thm_Formalism_RepresentationBoundsCohomology_TorsionBoundCyclotomic_freeGm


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
open Matrix
namespace Formalism.RepresentationBoundsCohomology.TorsionBoundCyclotomic
theorem _root_.solution : StatFreeGm' := by
  intro ℓ _ w m hm h2 hw U a D hD hP hc hex
  refine freeGm ℓ w m hm h2 hw U a D hD hP hc fun i j hij => ?_
  refine torsAll ℓ w m hm h2 hw U a D hD hP (fun i k j hik hkj x hx => ?_) (j - i - 1) i j (by omega)
  obtain ⟨z, rfl⟩ := (hex i k j hik hkj x).1 hx
  exact (hD i k j hik hkj).2.2.2.2 z
end Formalism.RepresentationBoundsCohomology.TorsionBoundCyclotomic
