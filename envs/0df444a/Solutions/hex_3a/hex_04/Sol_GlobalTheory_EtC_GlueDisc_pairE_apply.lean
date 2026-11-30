-- Prove2me | solution 1 for GlobalTheory.EtC.GlueDisc.pairE_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T19:46:00.079375+00:00
-- url     : https://prove2.me/submissions/fd72dfbc-736f-463e-969a-cdef3a524f00

import Mathlib
import Definitions.hex_aa.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProjectiveBundleFormulaOfUnitOnEtalePoints
import Definitions.hex_01.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TrivV
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_2f.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CotDComp
import Definitions.hex_d8.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsZeroChains
import Definitions.hex_c8.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryIso

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC GlobalTheory.EtC.CupSpec
noncomputable section
open GlobalTheory GlobalTheory.EtC GlobalTheory.EtC.GlueDisc
namespace GlobalTheory.EtC.GlueDisc
theorem _root_.solution (A B : Spc) (k : ℕ) (V : Scheme.{0}) (z : Sx (A ⨯ B) k V) :
    pairE A B k V z = (Sx.map prod.fst z, Sx.map prod.snd z) := by
  apply Prod.ext
  · change ((Types.binaryProductIso _ _).hom ((prodComparison (pe k V) A B) z)).1 = _
    rw [Types.binaryProductIso_hom_comp_fst_apply]
    exact ConcreteCategory.congr_hom (prodComparison_fst (pe k V) A B) z
  · change ((Types.binaryProductIso _ _).hom ((prodComparison (pe k V) A B) z)).2 = _
    rw [Types.binaryProductIso_hom_comp_snd_apply]
    exact ConcreteCategory.congr_hom (prodComparison_snd (pe k V) A B) z
end GlobalTheory.EtC.GlueDisc
