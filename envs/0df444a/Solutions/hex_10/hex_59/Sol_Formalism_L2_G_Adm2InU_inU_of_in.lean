-- Prove2me | solution 1 for Formalism.L2.G.Adm2InU.inU_of_in
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T20:46:45.137057+00:00
-- url     : https://prove2.me/submissions/27f31adc-e250-4c9d-8673-a11af7d44439

import Definitions.hex_cb.hex_8d.Def_Formalism_LocalToGlobal_GroupLattices_AdmissibleOfInclusion
import Definitions.hex_61.hex_8f.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_GandSaj
import Definitions.hex_60.hex_35.Def_Formalism_LocalToGlobal_GroupLattices_AdmissibleAtGeneratorPlaces
import Theorems.hex_88.hex_09.Thm_Formalism_MainNotions_Closed_imp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.Adm2InU
open scoped BigOperators
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions.G Formalism.MainNotions.WeilJacquetShalikaLaw Formalism.MainNotions Formalism.MainNotions.WeightDegreeSizes
variable {D : D7} {L : SizeData₂ D}
namespace Formalism.L2.G.Adm2InU
theorem _root_.solution {𝒞 : FamClass} (h : Formalism.L2.G.Adm2In.Adm2In 𝒞) : Adm2InU 𝒞 where
  pt0 := h.pt0
  ptTw := h.ptTw.imp fun _ _ _ ⟨x0, g⟩ => ⟨x0, fun x hx h1 i u μ _ hμ => g x hx h1 i u μ hμ⟩
  per0 := h.per0
  perTw := h.perTw.imp fun _ _ _ ⟨x0, g⟩ => ⟨x0, fun x hx h1 i hD u μ _ hμ => g x hx h1 i hD u μ hμ⟩
  serv := h.serv
  p10 := h.p10.imp fun _ _ _ ⟨x0, g⟩ => ⟨x0, fun x hx h1 i u => ⟨(g x hx h1 i u).1, fun w hw μ _ _ hQ y hy => (g x hx h1 i u).2 w hw μ hQ y hy⟩⟩
  dgt := h.dgt
  atG := h.atG.imp fun _ _ _ ⟨C1, _, ⟨x0, g⟩, hSg⟩ => ⟨C1, ⟨x0, fun x h1 hx i j w hj u hw μ _ φ hφ F hF => (g x h1 hx i).1 j w hj u hw μ φ hφ F hF⟩, hSg⟩
end Formalism.L2.G.Adm2InU
