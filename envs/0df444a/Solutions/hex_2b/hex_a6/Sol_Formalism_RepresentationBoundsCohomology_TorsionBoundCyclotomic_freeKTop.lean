-- Prove2me | solution 1 for Formalism.RepresentationBoundsCohomology.TorsionBoundCyclotomic.freeKTop
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T09:50:40.07505+00:00
-- url     : https://prove2.me/submissions/153ad79c-6b06-4c91-8723-351fb35ef9ec

import Definitions.hex_ae.hex_05.Def_Formalism_WachLatticeTwists_HodgeTateChains_ProductEqXiPowerSmulOne
import Definitions.hex_8d.hex_36.Def_Formalism_WachLatticeTwists_HodgeTateChains_HodgeTateFiltrations_UnitCongruenceGivesPerturbationStatement
import Definitions.hex_5b.hex_df.Def_Formalism_WachLatticeTwists_HodgeTateChains_HodgeTateFiltrations_CancelRight
import Theorems.hex_85.hex_8a.Thm_Formalism_RepresentationBoundsCohomology_TorsionBoundCyclotomic_freeK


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
theorem _root_.solution : StatFreeKTop := by
  intro ℓ _ InvariantsKilledOverCyclotomic H1K H1m H0m H0KQ H1KQ H0mQ H1mQ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ cupK b0 b1 cupKQ resQ
    res cup a0 a1 r0 cupQ al h1 h2 h3 h4 hinj hsur htf hker hpb hF y
  obtain ⟨z, hz⟩ := hsur (b1 y)
  obtain ⟨zm, hzm⟩ := freeK ℓ H1K H1m H0m H0KQ H0mQ H1mQ res cup a0 a1 r0 cupQ al h1 hinj htf hF y z
    (by rw [h3, ← hz, h4])
  obtain ⟨zK, hzK⟩ := hpb (((ℓ : ℤ_[ℓ]) ^ al) • z) zm (by rw [hzm, map_smul])
  obtain ⟨t, ht⟩ := hker (((ℓ : ℤ_[ℓ]) ^ al) • y - cupK zK) (by
    rw [map_sub, map_smul, h2, hzK, map_smul, hz, sub_self])
  exact ⟨zK, t, ht⟩
end Formalism.RepresentationBoundsCohomology.TorsionBoundCyclotomic
