-- Prove2me | solution 1 for PositivityTheory.FamInh.eq_of_forall_res
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T08:01:06.815197+00:00
-- url     : https://prove2.me/submissions/0ccbf623-6ac6-44d1-84fa-fe95afda9bf3

import Mathlib
import Definitions.hex_fd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsUniqueHcharOfFiniteOrder_ea3c3b0616a9bf04
import Definitions.hex_30.hex_9b.Def_GroundTheory_GlobalFields_GlobalArtinMap_Kernel
import Definitions.hex_3a.hex_2f.Def_GroundTheory_GlobalFields_ClassFieldConsequences_RayClassFieldLocal
import Definitions.hex_02.hex_6d.Def_GroundTheory_GlobalFields_GlobalReciprocity_Frobenius
import Definitions.hex_8b.hex_f5.Def_GroundTheory_GlobalFields_GlobalReciprocity_LocalSurjective
import Definitions.hex_b1.hex_77.Def_Development_WeilBound_CoreStatements_PlaceConnectedComponents_ArtinA
import Definitions.hex_30.hex_f5.Def_Development_WeilBound_CoreStatements_PlaceConnectedComponents_ArtinKer
import Definitions.hex_ab.hex_85.Def_Development_WeilBound_CoreStatements_PlaceConnectedComponents_IsOpenQuotientMapArt0
import Theorems.hex_9d.hex_53.Thm_PositivityTheory_FamInh_mem_of_forall_res

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Neutral.B1 Formalism.L2.Host GlobalTheory.HeckeGal
open GroundTheory.LocalField GroundTheory.Global GroundTheory.Global.SemiLocal
open PositivityTheory PositivityTheory.FamInh
variable (E Ω : Type) [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω]
variable {E Ω}
namespace PositivityTheory.FamInh
theorem _root_.solution {H H' : Subgroup (Gab E Ω)} (hH : IsClosed (H : Set (Gab E Ω)))
    (hH' : IsClosed (H' : Set (Gab E Ω)))
    (h : ∀ (L : IntermediateField E Ω) [FiniteDimensional E L] [IsAbelianGalois E L],
      H ≤ (res L).ker ↔ H' ≤ (res L).ker) : H = H' :=
  le_antisymm (fun _ hg => mem_of_forall_res hH' fun L _ _ hL => (h L).2 hL hg)
    (fun _ hg => mem_of_forall_res hH fun L _ _ hL => (h L).1 hL hg)
end PositivityTheory.FamInh
