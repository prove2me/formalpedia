-- Prove2me | solution 1 for Formalism.L2.G.Cmp.KLx_eq_KL
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T03:57:08.600693+00:00
-- url     : https://prove2.me/submissions/1eaeb44f-0727-4e80-bd9a-ff8e3fab7625

import Definitions.hex_b6.hex_ab.Def_Formalism_LocalRingCardinality_DataKerP
import Definitions.hex_0f.hex_b5.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_IsComplRatCompl
import Definitions.hex_15.hex_9c.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_ChainFirstChainK
import Theorems.hex_d9.hex_a3.Thm_Formalism_L2_G_Cmp_KLx_eq
import Theorems.hex_f0.hex_61.Thm_Formalism_BasicNotions_MemberForms_KL_spec


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions.G Formalism.BasicNotions NumberField
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.Cmp
variable {D : D7} (c : LatCmp D) (Tw : TwForms D) (u : D.what₂.Word) (w : D.what₂.places.Pl)
  (h : GIdx D.host (D.mem u).A.T (D.what₂.places.resChar w)) {Fl : Fills (D.gat u w h)} (Lv : Levels Fl)
variable {c Tw u w h Lv}
namespace Formalism.L2.G.Cmp
theorem _root_.solution (j : ℕ) (hK : (Tw.fm u (D.what₂.muAt w)).KRat j) :
    KLx Tw u w j = (Tw.fm u (D.what₂.muAt w)).KL j hK :=
  LinearMap.ext fun x => KLx_eq j x _ ((Tw.fm u (D.what₂.muAt w)).KL_spec j hK x)
end Formalism.L2.G.Cmp
