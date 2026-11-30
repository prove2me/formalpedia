-- Prove2me | solution 1 for LateralTheory.EtaleFoundations.etale_tate_twist_generator_root_change_of_local_primitive_root_powers
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T22:02:29.395281+00:00
-- url     : https://prove2.me/submissions/1c3c8fa2-bf81-410c-ac38-1900179d644c

import Definitions.hex_5a.hex_1e.Def_Development_EtaleCohomology_TateTwists_EtaleTateTwistLocalGenerationAndRootCompatOfPart
import Definitions.hex_8d.hex_b0.Def_Development_EtaleCohomology_TateTwists_EtaleTateTwistGeneratorRestrictionAndRootChangeH
import Theorems.hex_c8.hex_ca.Thm_LateralTheory_EtaleFoundations_GenIsoSurjRootPf_res_twGen
import Theorems.hex_d6.hex_95.Thm_LateralTheory_EtaleFoundations_GenIsoSurjRootPf_twGen_pow

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
noncomputable section
open LateralTheory.EtaleFoundations.GenIsoSurjRootPf
namespace LateralTheory.EtaleFoundations
theorem _root_.solution
    (hp : LateralTheory.EtaleFoundations.EtalePrimitiveRootsLocallyPowersOfEachOther) :
    LateralTheory.EtaleFoundations.EtaleTateTwistGeneratorRestrictionAndRootChange := by
  intro q _ j
  refine ⟨fun V U g ζ => res_twGen q j g ζ, fun U ζ ξ => ?_⟩
  obtain ⟨S, hS, h⟩ := hp q U ζ ξ
  refine ⟨S, hS, fun V g hg => ?_⟩
  obtain ⟨a, ha⟩ := h V g hg
  exact ⟨_, (res_twGen q j g ξ).trans (twGen_pow q j (ζ.map g.appTop.hom) (ξ.map g.appTop.hom) a ha)⟩
end LateralTheory.EtaleFoundations
