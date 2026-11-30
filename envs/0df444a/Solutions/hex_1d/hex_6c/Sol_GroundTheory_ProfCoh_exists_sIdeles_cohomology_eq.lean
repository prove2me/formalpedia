-- Prove2me | solution 1 for GroundTheory.ProfCoh.exists_sIdeles_cohomology_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T10:51:01.593126+00:00
-- url     : https://prove2.me/submissions/1ade2c13-5e90-4395-8911-50909d3beb52

import Mathlib
import Definitions.hex_f2.hex_11.Def_GroundTheory_GlobalFields_IdeleGroups_SIdeleGroups_Galois
import Definitions.hex_82.hex_5c.Def_GroundTheory_GlobalFields_IdeleGroups_GaloisOnAdeles_Action
import Definitions.hex_74.hex_30.Def_GroundTheory_ProfiniteCohomology_ColimitUnion
import Definitions.hex_32.hex_f8.Def_GroundTheory_ProfiniteCohomology_GlobalClassFormation_IdeleCohomology_ExistsSIdelesCohomologyEqZero
import Theorems.hex_2a.hex_81.Thm_GroundTheory_ProfCoh_exists_mem_sIdelesSubmodule
import Theorems.hex_e7.hex_95.Thm_GroundTheory_ProfCoh_cohomologyMap_comp
import Theorems.hex_34.hex_1c.Thm_GroundTheory_ProfCoh_exists_cohomologyMap_subtype_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.ProfCoh
open CategoryTheory IsDedekindDomain NumberField GroundTheory.Global GroundTheory.Global.IdeleGroup
  GroundTheory.Global.AdeleBaseChange
variable (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
variable [IsGalois K L]
namespace GroundTheory.ProfCoh
theorem _root_.solution (n : ℕ) (S₀ : Finset (HeightOneSpectrum (𝓞 K)))
    (x : cohomology (ideleRep K L) n) :
    ∃ S, S₀ ⊆ S ∧ ∃ y : cohomology ((ideleRep K L).subrepresentation (sIdelesSubmodule K L S)
        (sIdelesSubmodule_stable K L S)) n,
      (cohomologyMap (Rep.subtype (ideleRep K L) (sIdelesSubmodule K L S)
        (sIdelesSubmodule_stable K L S)) n).hom y = x := by
  classical
  obtain ⟨S, y, hy⟩ := exists_cohomologyMap_subtype_eq (ideleRep K L) (sIdelesSubmodule K L)
    (sIdelesSubmodule_mono K L) (sIdelesSubmodule_stable K L) (exists_mem_sIdelesSubmodule K L) n x
  have h : S ≤ S ∪ S₀ := Finset.subset_union_left
  refine ⟨S ∪ S₀, Finset.subset_union_right, (cohomologyMap (subrepInclusion (ideleRep K L)
    (sIdelesSubmodule K L) (sIdelesSubmodule_mono K L) (sIdelesSubmodule_stable K L) h) n).hom y,
    ?_⟩
  have e := subrepInclusion_comp_subtype (ideleRep K L) (sIdelesSubmodule K L)
    (sIdelesSubmodule_mono K L) (sIdelesSubmodule_stable K L) h
  rw [← hy, ← ModuleCat.comp_apply, ← cohomologyMap_comp, e]
end GroundTheory.ProfCoh
