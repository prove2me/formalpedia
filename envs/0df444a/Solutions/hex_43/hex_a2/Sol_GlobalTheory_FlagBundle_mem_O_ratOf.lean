-- Prove2me | solution 1 for GlobalTheory.FlagBundle.mem_O_ratOf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T09:14:39.892646+00:00
-- url     : https://prove2.me/submissions/8400f503-8492-461f-b404-d141754ceaf2

import Mathlib
import Definitions.hex_3a.hex_90.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_InducedModelMorphismCompStructureMap
import Definitions.hex_73.hex_05.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_MemRiemannRochSpaceIffRegularAtEverywhere
import Definitions.hex_0d.hex_28.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ValRSpMapFromSpecStalk
import Theorems.hex_16.hex_a5.Thm_GlobalTheory_Adelic_projSys_gen_mem
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FlagBundle
open AlgebraicGeometry CategoryTheory ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.ZH GlobalTheory.Cartier
variable {ι : Type} {m : ι → ℕ}
variable {F : Type} [Field F] {Ω Ω' : Type} [Field Ω] [Algebra F Ω] [Field Ω'] [Algebra F Ω']
variable (Y : GlobalTheory.ProjVar.Var F)
variable {Y}
namespace GlobalTheory.FlagBundle
theorem _root_.solution {y : Y.X} {g : Y.Fn} : g ∈ (ratOf Y).O y ↔ RegAt y g := by
  constructor
  · rintro ⟨U, a, hy, rfl⟩
    exact (valF_fromSpecStalk (gen_mem hy) a).symm ▸ regAt_fnOf hy _ a
  · intro h
    obtain ⟨U, hy, a, rfl⟩ := h.exists_fnOf
    exact ⟨U, a, hy, valF_fromSpecStalk (gen_mem hy) a⟩
end GlobalTheory.FlagBundle
