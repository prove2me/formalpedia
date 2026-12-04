-- Prove2me | solution 1 for GlobalTheory.AutInhab.ofSignature_spec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T20:16:42.882243+00:00
-- url     : https://prove2.me/submissions/740b123d-113f-4680-9917-6aaa465220b3

import Mathlib
import Definitions.hex_6c.hex_a0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_GlobAut
import Definitions.hex_d5.hex_a1.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_AdelstabL
import Definitions.hex_6e.hex_dc.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_SignatureConjugationInvariant
import Definitions.hex_13.hex_f0.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_SignatureExists
import Definitions.hex_7d.hex_48.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HostCmData
import Definitions.hex_cc.hex_af.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ImportsBisExtra
import Definitions.hex_ec.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_InclEIntMem
import Definitions.hex_92.hex_94.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsFrameOfHasSignature

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix IsDedekindDomain Formalism.MainNotions.S Formalism.UG
open scoped TensorProduct
open GlobalTheory GlobalTheory.AutInhab
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E]
namespace GlobalTheory.AutInhab
theorem _root_.solution (cm : Formalism.BasicNotions.CMData F E) (p q : ℕ) :
    (ofSignature cm p q).n = p + q ∧ ∀ v, (ofSignature cm p q).pAt v = p ∧ (ofSignature cm p q).qAt v = q :=
  ⟨rfl, fun _ => ⟨card_firstSigns_true (n := p + q) rfl, card_firstSigns_false (n := p + q) rfl⟩⟩
end GlobalTheory.AutInhab
