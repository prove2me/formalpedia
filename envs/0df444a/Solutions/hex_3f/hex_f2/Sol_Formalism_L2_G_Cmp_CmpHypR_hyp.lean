-- Prove2me | solution 1 for Formalism.L2.G.Cmp.CmpHypR.hyp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T01:02:26.652258+00:00
-- url     : https://prove2.me/submissions/bedaa4f3-88cf-431e-8d4a-591616a52504

import Definitions.hex_43.hex_de.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_LatticeComparisonCompatible
import Definitions.hex_80.hex_4f.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_MRatSpanOf
import Definitions.hex_e8.hex_f0.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_SpanImageOfSurj
import Theorems.hex_63.hex_1d.Thm_Formalism_L2_G_Cmp_span_image_of_surj
import Theorems.hex_d0.hex_0c.Thm_Formalism_L2_G_Cmp_cmpRec_rat
import Theorems.hex_d7.hex_c6.Thm_Formalism_L2_G_Cmp_evG_sep
import Theorems.hex_ae.hex_a1.Thm_Formalism_L2_G_Cmp_li_of_rat
import Theorems.hex_4f.hex_5f.Thm_Formalism_L2_G_Cmp_ratFn_iff
import Theorems.hex_7a.hex_87.Thm_Formalism_TwoAdicCyclotomicDecomposition_AdmissibleUnits_inj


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
open Formalism.MainNotions.G Formalism.BasicNotions Formalism.L2.Forms NumberField
variable {D : D7} {X : Formalism.L2.Herm.Herm0 D}
namespace Formalism.L2.G.Cmp
namespace CmpHypR
theorem _root_.solution {T : ∀ u : D.what₂.Word, Forms0 D u} {Gt : GatTies D} {I : CmpIn D X} (H : CmpHypR T Gt I) :
    CmpHyp T Gt I where
  ex := H.ex
  uniq := H.uniq
  pos := H.pos
  chi := H.chi
  li := fun u w hg =>
    li_of_rat (I.embW u w hg) (evG (D.gat u w hg))
      (cmpL (e := I.embW u w hg) (H.ex u w hg) (H.uniq u w hg)).toAddMonoidHom (evG_sep _)
      (fun a x => (cmpL (e := I.embW u w hg) (H.ex u w hg) (H.uniq u w hg)).map_smulₛₗ a x)
      (fun x => (ratFn_iff _ _ _).1 (cmpRec_rat T Gt I u w hg x)) (H.inj u w hg) _
      ((D.fm u).lat 0).b.linearIndependent
  latM := fun u w hg =>
    span_image_of_surj (D.gat u w hg).P (D.gat u w hg).comp (I.embW u w hg) (D.gat u w hg).M
      (cmpL (e := I.embW u w hg) (H.ex u w hg) (H.uniq u w hg)) (intW D.what₂.places w)
      (fun a ha => (I.embW_int u w hg a).1 ha) _ (H.surj u w hg) (H.lat u w hg) (H.desc u w hg)
end CmpHypR
end Formalism.L2.G.Cmp
