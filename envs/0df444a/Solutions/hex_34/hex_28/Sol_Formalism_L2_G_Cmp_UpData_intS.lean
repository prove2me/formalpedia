-- Prove2me | solution 1 for Formalism.L2.G.Cmp.UpData.intS
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T00:48:59.256116+00:00
-- url     : https://prove2.me/submissions/ea09dc11-3de1-4aa6-9836-9a04e33aa94d

import Definitions.hex_74.hex_cb.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_ChainFirstChainKMem
import Definitions.hex_36.hex_73.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_MRatSpanRec
import Definitions.hex_42.hex_23.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_SpanImageEq
import Theorems.hex_46.hex_90.Thm_Formalism_L2_G_Cmp_span_image_eq
import Theorems.hex_68.hex_88.Thm_Formalism_G0_AllButLESmithP_up
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.Cmp
open Formalism.MainNotions.G Formalism.BasicNotions NumberField
variable {D : D7} (c : LatCmp D) (Tw : TwForms D) (u : D.what₂.Word) (w : D.what₂.places.Pl)
  (h : GIdx D.host (D.mem u).A.T (D.what₂.places.resChar w)) {Fl : Fills (D.gat u w h)} (Lv : Levels Fl)
variable {c Tw u w h Lv}
namespace Formalism.L2.G.Cmp
namespace UpData
theorem _root_.solution (X : UpData c Tw u w h Lv) (hd : DescUp c u w h Lv) (j : ℕ) (hj : j + 1 ≤ D.R.m) :
    Submodule.span (D.gat u w h).O
      (X.up.cmpS j '' (((Tw.fm u (D.what₂.muAt w)).lat (j + 1)).L : Set ((Tw.fm u (D.what₂.muAt w)).lat (j + 1)).V)) =
      Lv.Int (j + 1) := by
  have h0 : (X.up.cmpS j : ((Tw.fm u (D.what₂.muAt w)).lat (j + 1)).V → Lv.Fm (j + 1)) = fun x => (X.phi j hj x).1 :=
    funext fun x => X.cmpS_apply j hj x
  rw [h0]
  exact span_image_eq (Fl.Pj (j + 1)) (Lv.comp (j + 1)) (c.embW u w h) (Lv.Int (j + 1)) (intW D.what₂.places w)
    (fun a ha => (c.embW_int u w h a).1 ha) (X.phi j hj) _ (X.lat j hj) (hd j hj)
end UpData
end Formalism.L2.G.Cmp
