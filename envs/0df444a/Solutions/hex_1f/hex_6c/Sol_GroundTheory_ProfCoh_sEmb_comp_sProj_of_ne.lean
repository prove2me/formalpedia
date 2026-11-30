-- Prove2me | solution 1 for GroundTheory.ProfCoh.sEmb_comp_sProj_of_ne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T12:40:44.75573+00:00
-- url     : https://prove2.me/submissions/c7ab68d5-249c-4b17-ab47-5a5ae691f106

import Mathlib
import Definitions.hex_cc.hex_8b.Def_GroundTheory_GlobalFields_IdeleGroups_SIdeleGroups_Decomposition
import Definitions.hex_f4.hex_24.Def_GroundTheory_ProfiniteCohomology_GlobalClassFormation_IdeleCohomology_Infinite
import Definitions.hex_af.hex_40.Def_GroundTheory_ProfiniteCohomology_GlobalClassFormation_IdeleCohomology_Integral
import Definitions.hex_32.hex_f8.Def_GroundTheory_ProfiniteCohomology_GlobalClassFormation_IdeleCohomology_ExistsSIdelesCohomologyEqZero
import Definitions.hex_3d.hex_96.Def_GroundTheory_ProfiniteCohomology_GlobalClassFormation_IdeleCohomology_SDecomposition
import Theorems.hex_5f.hex_32.Thm_GroundTheory_ProfCoh_sEmbInf_comp_sIntegerProj
import Theorems.hex_34.hex_1e.Thm_GroundTheory_ProfCoh_sEmbFin_comp_sIntegerProj
import Theorems.hex_84.hex_d0.Thm_GroundTheory_ProfCoh_sEmbInt_comp_sIntegerProj_of_ne
import Theorems.hex_5a.hex_51.Thm_GroundTheory_ProfCoh_sEmbInt_comp_infinite
import Theorems.hex_8b.hex_2e.Thm_GroundTheory_ProfCoh_sEmbInt_comp_finite
import Theorems.hex_f0.hex_69.Thm_GroundTheory_ProfCoh_finiteEmbedAboveRep_comp_finiteProjAboveRep_of_ne
import Theorems.hex_5a.hex_a7.Thm_GroundTheory_ProfCoh_finiteEmbedAboveRep_comp_infiniteProjAboveRep
import Theorems.hex_76.hex_ca.Thm_GroundTheory_ProfCoh_infiniteEmbedAboveRep_comp_finiteProjAboveRep
import Theorems.hex_3c.hex_07.Thm_GroundTheory_ProfCoh_infiniteEmbedAboveRep_comp_infiniteProjAboveRep_of_ne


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
open CategoryTheory Limits IsDedekindDomain NumberField GroundTheory.Global GroundTheory.Global.IdeleGroup
  GroundTheory.Global.SemiLocal GroundTheory.Global.AdeleBaseChange
universe u
variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  (S : Finset (HeightOneSpectrum (𝓞 K)))
namespace GroundTheory.ProfCoh
theorem _root_.solution (i j : SIndex K S) (h : i ≠ j) :
    sEmb (L := L) S i ≫ sProj S j = 0 := by
  rcases i with v | v | v <;> rcases j with v' | v' | v'
  · exact infiniteEmbedAboveRep_comp_infiniteProjAboveRep_of_ne fun e => h (by rw [e])
  · exact infiniteEmbedAboveRep_comp_finiteProjAboveRep v v'.1
  · exact sEmbInf_comp_sIntegerProj S v v'
  · exact finiteEmbedAboveRep_comp_infiniteProjAboveRep v' v.1
  · exact finiteEmbedAboveRep_comp_finiteProjAboveRep_of_ne fun e => h (by rw [Subtype.ext e])
  · exact sEmbFin_comp_sIntegerProj S v v'
  · exact sEmbInt_comp_infinite S v v'
  · exact sEmbInt_comp_finite S v v'
  · exact sEmbInt_comp_sIntegerProj_of_ne S fun e => h (by rw [e])
end GroundTheory.ProfCoh
