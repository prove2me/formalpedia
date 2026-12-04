-- Prove2me | solution 1 for GlobalTheory.EtaProduct.mult_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T08:06:33.070253+00:00
-- url     : https://prove2.me/submissions/490ccdb0-d125-4241-b7d2-0d52be7ad838

import Mathlib
import Definitions.hex_39.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsHalfIdem
import Definitions.hex_67.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CharacterAtInertComponent
import Definitions.hex_0a.hex_af.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsUnramifiedHeckeCharHalfExponentRestrictQua
import Definitions.hex_ff.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIdeleAt
import Definitions.hex_3e.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHeckeCharacterOfUnitaryTensorIdeles
import Definitions.hex_c0.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaTildeHeckeCharSplitMulSignOfNormFormula

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open IsDedekindDomain NumberField
open scoped TensorProduct Pointwise
open GlobalTheory GlobalTheory.EtaProduct
variable {E : Type} [Field E] [NumberField E]
namespace GlobalTheory.EtaProduct
theorem _root_.solution (s : E ≃ₐ[ℚ] E) (Q : HeightOneSpectrum (𝓞 E)) (hQ : s • Q.asIdeal = Q.asIdeal) (B : Ideal (𝓞 E)) :
    multiplicity Q.asIdeal (s • B) = multiplicity Q.asIdeal B := by
  have := multiplicity_map_eq (MulDistribMulAction.toMulEquiv (Ideal (𝓞 E)) s) (a := Q.asIdeal) (b := B)
  rwa [MulDistribMulAction.toMulEquiv_apply, MulDistribMulAction.toMulEquiv_apply, hQ] at this
end GlobalTheory.EtaProduct
