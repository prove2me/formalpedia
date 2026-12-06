-- Prove2me | Definitions.hex_64.hex_3d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_ArchimedeanH0Cards_CardKerRangeAlt
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_ArchimedeanH0Cards_CardKerRangeAlt
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T01:19:09.890921+00:00
-- url     : https://prove2.me/theorems/643db697-3864-5dcb-a184-646d731021fc
-- title:
--   Card Ker Range Alt
-- statement:
--   Definitions and structural lemmas for Card Ker Range Alt, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PatchingModules/ArchimedeanH0Cards/CardKerRangeAlt.lean

import Definitions.hex_ad.hex_05.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_ArchimedeanH0Cards_ObstructionBoundFromDuality
import Theorems.hex_a0.hex_73.Thm_Formalism_L2_Pj_FJ_FnVia_smul_apply
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a
import Theorems.hex_00.hex_09.Thm_UpperTheory_V_ThmBab_b
import Theorems.hex_07.hex_50.Thm_UpperTheory_V_W_Det_mem_ker

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Filter ReciprocityTheory.Gal UpperTheory.V.W UpperTheory.V.Pa UpperTheory.V.Pa.B2
def Zu {A G : Type} [CommRing A] [Group G] [TopologicalSpace G] (M : FRep A G) (J : Subgroup G) :
    Submodule A (G → M.X) where
  carrier := {z | z ∈ Z1 M.ρ ∧ ∀ g ∈ J, z g = 0}
  zero_mem' := ⟨zero_mem _, fun _ _ => rfl⟩
  add_mem' := by
    rintro a b ⟨a1, a2⟩ ⟨b1, b2⟩
    exact ⟨add_mem a1 b1, fun g hg => by rw [Pi.add_apply, a2 g hg, b2 g hg, add_zero]⟩
  smul_mem' := by
    rintro c a ⟨a1, a2⟩
    exact ⟨Submodule.smul_mem _ c a1, fun g hg => by rw [Pi.smul_apply, a2 g hg, smul_zero]⟩
def kerRep {A G : Type} [CommRing A] [Group G] [TopologicalSpace G] (M M' : FRep A G) (u : M.X →ₗ[A] M'.X)
    (hu : ∀ g m, u (M.ρ g m) = M'.ρ g (u m)) : FRep A G where
  X := LinearMap.ker u
  ρ := Representation.subrepresentation M.ρ (LinearMap.ker u) (fun g m hm => by
    show u (M.ρ g m) = 0
    rw [hu, LinearMap.mem_ker.1 hm, map_zero])
  cont := Continuous.subtype_mk (M.cont.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))) _


