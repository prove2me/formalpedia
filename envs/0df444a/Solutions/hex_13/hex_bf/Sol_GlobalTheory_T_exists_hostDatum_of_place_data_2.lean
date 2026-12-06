-- Prove2me | solution 2 for GlobalTheory.T.exists_hostDatum_of_place_data
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T01:54:15.955943+00:00
-- url     : https://prove2.me/submissions/3ad1abda-05f4-4acb-a56a-6c00128c9e1f

import Mathlib
import Definitions.hex_e9.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsHostDatumOfPlaceData
import Definitions.hex_32.hex_8d.Def_Formalism_LocalToGlobal_UnitaryNorms_DatumS
import Definitions.hex_03.hex_44.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_HostPins
import Definitions.hex_fd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsUniqueHcharOfFiniteOrder_ea3c3b0616a9bf04
import Definitions.hex_ea.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsHostDatumOfPlaceDataStatement
import Theorems.hex_3e.hex_ef.Thm_GlobalTheory_HostDatumExists_exists_hostDatum


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.L2 Formalism.L2.Host GlobalTheory.Published GlobalTheory.Mem.HD
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : GlobalArtinReciprocity → ∀ (D : D7) (L : SizeData₂ D) (hT : GatTies D) (Gi : G.Inst D L) (Gl : G.LatInst D) (K : G.Consts) (Y : DivX D) (cX : ExtraC) (ex : Extra D L hT Gi Gl K Y cX) (T : LinkedFamilyData ex), HostPins D ex.nch → ∀ B : PlacesOverCommonPrime D.host, ∃ hd : HostDatumC T, hd.d3b = B := by
  first | exact @GlobalTheory.HostDatumExists.exists_hostDatum | exact GlobalTheory.HostDatumExists.exists_hostDatum | (intros; apply GlobalTheory.HostDatumExists.exists_hostDatum <;> assumption)
end _root_.GlobalTheory.T
