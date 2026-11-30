-- Prove2me | Definitions.hex_32.hex_f8.Def_GroundTheory_ProfiniteCohomology_GlobalClassFormation_IdeleCohomology_ExistsSIdelesCohomologyEqZero
-- name    : GroundTheory_ProfiniteCohomology_GlobalClassFormation_IdeleCohomology_ExistsSIdelesCohomologyEqZero
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-29T08:53:04.26008+00:00
-- url     : https://prove2.me/theorems/32f81d49-6c9f-4473-848b-8f0b8a008c23
-- title:
--   Exists SIdeles Cohomology Eq Zero
-- statement:
--   Definitions and structural lemmas for Exists SIdeles Cohomology Eq Zero, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/GlobalClassFormation/IdeleCohomology/ExistsSIdelesCohomologyEqZero.lean

import Mathlib
import Definitions.hex_f2.hex_11.Def_GroundTheory_GlobalFields_IdeleGroups_SIdeleGroups_Galois
import Definitions.hex_82.hex_5c.Def_GroundTheory_GlobalFields_IdeleGroups_GaloisOnAdeles_Action
import Definitions.hex_74.hex_30.Def_GroundTheory_ProfiniteCohomology_ColimitUnion
import Theorems.hex_5b.hex_fd.Thm_GroundTheory_Global_IdeleGroup_placesAbove_mono
import Theorems.hex_98.hex_0f.Thm_GroundTheory_Global_IdeleGroup_sIdeles_mono

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.ProfCoh
open CategoryTheory IsDedekindDomain NumberField GroundTheory.Global GroundTheory.Global.IdeleGroup
  GroundTheory.Global.AdeleBaseChange
variable (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
noncomputable abbrev ideleRep : Rep ℤ Gal(L/K) :=
  Rep.ofMulDistribMulAction Gal(L/K) (IdeleGroup L)
noncomputable def sIdelesSubmodule (S : Finset (HeightOneSpectrum (𝓞 K))) :
    Submodule ℤ (ideleRep K L) :=
  (Subgroup.toAddSubgroup (sIdeles (placesAbove L (S : Set (HeightOneSpectrum (𝓞 K)))))).toIntSubmodule
omit [NumberField K] in

theorem sIdelesSubmodule_mono : Monotone (sIdelesSubmodule K L) := fun _ _ h _ ha =>
  sIdeles_mono (placesAbove_mono (Finset.coe_subset.2 h)) ha
omit [NumberField K] in

theorem sIdelesSubmodule_stable (S : Finset (HeightOneSpectrum (𝓞 K))) (g : Gal(L/K)) :
    sIdelesSubmodule K L S ≤ (sIdelesSubmodule K L S).comap ((ideleRep K L).ρ g) := fun _ ha =>
  smul_mem_sIdeles_placesAbove _ g ha
variable [IsGalois K L]
end GroundTheory.ProfCoh


