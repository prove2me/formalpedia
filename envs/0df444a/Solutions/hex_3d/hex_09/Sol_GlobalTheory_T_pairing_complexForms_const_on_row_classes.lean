-- Prove2me | solution 1 for GlobalTheory.T.pairing_complexForms_const_on_row_classes
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T12:47:03.219141+00:00
-- url     : https://prove2.me/submissions/bbd42a37-0927-4195-ae42-72c6205de54d

import Mathlib
import Definitions.hex_aa.hex_55.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PairingComplexFormsConstOnRowClasses
import Definitions.hex_66.hex_94.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_InnerEqOfNormSq
import Definitions.hex_8b.hex_a5.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_StdLvPr
import Definitions.hex_3b.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IpMtTie
import Definitions.hex_da.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_IsClassSumPairingFormsLat
import Definitions.hex_4d.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PairingComplexFormsConstOnRowClassesStatement

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Df
attribute [local instance] GlobalTheory.Mem.Col2.starE
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {B : Base} {X : PreX B.toPre} (I : TC B X) (hX : B.fields.Ok) (a : I.ι) (F G : MtCx I a) (d d' : (rowS I a).D), (rowS I a).cls d = (rowS I a).cls d' → pairB B.wts.sgTrue (MvPolynomial.map (starRingEnd ℂ) (F.1 d)) (G.1 d) = pairB B.wts.sgTrue (MvPolynomial.map (starRingEnd ℂ) (F.1 d')) (G.1 d') := by
  first | exact @GlobalTheory.Mem.Df.pairB_conj_cls_eq | exact GlobalTheory.Mem.Df.pairB_conj_cls_eq | (intros; apply GlobalTheory.Mem.Df.pairB_conj_cls_eq <;> assumption)
end _root_.GlobalTheory.T
