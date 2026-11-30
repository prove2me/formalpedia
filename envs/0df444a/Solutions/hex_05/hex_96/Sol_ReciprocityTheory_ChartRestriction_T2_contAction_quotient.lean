-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.T2.contAction_quotient
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T05:28:38.600459+00:00
-- url     : https://prove2.me/submissions/d5ecb5ed-9682-4761-b425-15232521008c

import Mathlib
import Definitions.hex_09.hex_e1.Def_Formalism_WachLatticeTwists_LatticeDualFibres_FibreDualStable
import Definitions.hex_03.hex_df.Def_Formalism_WachLatticeTwists_CharacterSplitJumps_Statement
import Definitions.hex_25.hex_47.Def_Formalism_WachLatticeTwists_CoprimeLiftBounds_Statement
import Definitions.hex_60.hex_6f.Def_Formalism_GaloisCohomology_LocalTateDualityK
import Definitions.hex_54.hex_2b.Def_ReciprocityTheory_Hypotheses_GalCohDefs
import Definitions.hex_b8.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataNLoc
import Definitions.hex_ed.hex_ca.Def_ReciprocityTheory_ReductiveGroups_TraceFormulas_LatDefs

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.T2
open Formalism.NG Formalism.RepresentationBoundsCohomology.LOC Formalism.RepresentationBoundsCohomology.JT Formalism.RepresentationBoundsCohomology.BR
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal
variable [hT2Core : Fact Core]
namespace ReciprocityTheory.ChartRestriction.T2
theorem _root_.solution {O G V : Type} [CommRing O] [Group G] [TopologicalSpace G] [AddCommGroup V] [Module O V]
    [TopologicalSpace V] [IsTopologicalAddGroup V] {ρ : Representation O G V} (h : ContAction ρ)
    (T : Submodule O V) (hT : StableUnder ρ T) : ContAction (ρ.quotient T hT) := hT2Core.out.elem.contQuot h T hT
end ReciprocityTheory.ChartRestriction.T2
